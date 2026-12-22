import M10Normal

namespace Trichotomy.Algorithm
variable {T : Type}

def eval (σ : T → V) (w : List T) : V := (w.map σ).prod
@[simp] theorem eval_append (σ : T → V) (u v : List T) :
    eval σ (u ++ v) = eval σ u * eval σ v := by simp [eval]
@[simp] theorem eval_nil (σ : T → V) : eval σ [] = 1 := rfl
@[simp] theorem eval_single (σ : T → V) (t : T) : eval σ [t] = σ t := by simp [eval]

structure Stream.Valid (r : Stream) (s : ℕ → Cantor) : Prop where
  start : 0 ∈ r.states
  closed : ∀ i ∈ r.states, r.next i ∈ r.states
  out : ∀ i ∈ r.states, s i 0 = r.bit i
  shift : ∀ i ∈ r.states, PiNat.shift (s i) = s (r.next i)

structure Program.Valid (P : Program T) (σ : T → V) : Prop where
  edge : ∀ t p q, (t,p,q) ∈ P.edges → Branch (σ t) q p
  cover : ∀ t (x : Cantor), ∃ p q, (t,p,q) ∈ P.edges ∧ p.length ≤ P.depth ∧
    q.length ≤ P.depth ∧ x ∈ PiNat.wordCylinder p

theorem prefix_append (p : Word) (b : Bool) (x : LiftedVertex) :
    liftPrefix (p ++ [b]) x = liftPrefix p (liftChild b x) := by
  apply LiftedVertex.ext
  · exact PiNat.prependWord_append p [b] x.ray
  · simp [liftPrefix,liftChild]; omega

theorem lift_action {g : V} {p q : Word} (h : Branch g p q) (x : LiftedVertex) :
    g • liftPrefix p x = liftPrefix q x := by
  apply LiftedVertex.ext
  · exact h x.ray
  · rw [lifted_smul_height]
    simp only [liftPrefix]
    rw [h.displacement_eq (PiNat.prependWord_mem_wordCylinder p x.ray)]
    simp only [branchChange]
    omega

namespace Program
variable {P : Program T} {σ : T → V} {s : ℕ → Cantor}

def Match (s : ℕ → Cantor) (i : Option ℕ) (x : LiftedVertex) : Prop :=
  ∀ j, i = some j → x.ray = s j

theorem sound (hp : P.Valid σ) (hs : P.ray.Valid s) {d : Node} {w : List T}
    (h : P.grammar.Derives d w) (x : LiftedVertex) (hx : Match s d.1 x) :
    eval σ w • liftPrefix d.2.2 x = liftPrefix d.2.1 x := by
  induction h generalizing x with
  | leaf hr =>
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨p,_,he⟩ := List.mem_map.mp hr
      cases he
      simp
    · obtain ⟨⟨t,p,q⟩,ht,he⟩ := List.mem_map.mp hr
      cases he
      rw [eval_single]
      exact lift_action (hp.edge _ _ _ ht) _
  | copy hr _ ih =>
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨⟨p,q⟩,_,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨b,_,he⟩ := List.mem_map.mp hr
      cases he
      simp only [prefix_append]
      exact ih _ (by simp [Match])
    · obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨⟨p,q⟩,_,hr⟩ := List.mem_flatMap.mp hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with he | he
      · cases he
        exact ih _ (by simp [Match])
      · cases he
        have hxi := hx i rfl
        have hm : Match s (some (P.ray.next i)) (liftParent x) := by
          intro j hj
          cases hj
          change PiNat.shift x.ray = _
          rw [hxi,hs.shift i hi]
        have h' := ih _ hm
        simp only [prefix_append, ← hs.out i hi, ← hxi,liftChild_head_parent] at h'
        exact h'
  | fork hr _ _ ih ik =>
    obtain ⟨i,_,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨⟨p,q⟩,_,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨r,_,he⟩ := List.mem_map.mp hr
    cases he
    rw [eval_append,mul_smul,ik x hx,ih x hx]

theorem path (hp : P.Valid σ) (w : List T) (x : LiftedVertex) :
    P.Reach [] x [] ((eval σ w)⁻¹ • x) w := by
  induction w using List.reverseRecOn with
  | nil => simpa using (Reach.start (P := P) x)
  | append_singleton w t ih =>
    let y := (eval σ w)⁻¹ • x
    obtain ⟨p,q,he,hp',hq',ξ,hξ⟩ := hp.cover t y.ray
    let z : LiftedVertex := ⟨ξ,y.height - p.length⟩
    have hy : liftPrefix p z = y := by
      apply LiftedVertex.ext
      · exact hξ
      · simp [liftPrefix,z]
    have hq : (σ t)⁻¹ • y = liftPrefix q z := by
      rw [← hy]
      exact lift_action (hp.edge _ _ _ he).inv _
    change P.Reach [] x [] y w at ih
    rw [← hy] at ih
    have h₁ := ih.strip (by simpa using hp')
    simp only [List.nil_append] at h₁
    have h₂ := h₁.flat (show P.Flat p q [t] from ⟨hp',hq',P.edge he⟩)
    rw [eval_append,eval_single,mul_inv_rev,mul_smul]
    change P.Reach [] x [] ((σ t)⁻¹ • y) _
    rw [hq]
    exact Reach.restore (q := []) (s := q) (by simpa using h₂) (by simpa using hq')

theorem close_arms (hs : P.ray.Valid s) {p q a : Word} {x z : LiftedVertex}
    {u v : List T} {i : ℕ} (hi : i ∈ P.ray.states) (hx : x.ray = s i)
    (d : P.Down p x a z u) (e : P.Up a z q x v) : P.D (some i) p q (u ++ v) := by
  induction d generalizing i q v with
  | nil =>
    cases e with
    | flat f => rw [List.nil_append]; exact P.specialize hi f.left f.right f.proof
    | step e _ => exact False.elim ((not_le_of_gt (liftParent_height_lt _)) e.height)
  | @step p r a x z u v f d ih =>
    cases e with
    | flat _ => exact False.elim ((not_le_of_gt (liftParent_height_lt _)) d.height)
    | step e k =>
      have hy : (liftParent x).ray = s (P.ray.next i) := by
        change PiNat.shift x.ray = _
        rw [hx,hs.shift i hi]
      have h := ih (hs.closed i hi) hy e
      rw [show x.ray 0 = P.ray.bit i from (congrFun hx 0).trans (hs.out i hi)] at h
      have m := P.descend hi f.right k.left h
      have hmode : some i ∈ allModes P.ray := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
      simp only [List.append_assoc]
      have res := P.join hmode f.left f.right k.right (P.specialize hi f.left f.right f.proof)
        (P.join hmode f.right k.left k.right m (P.specialize hi k.left k.right k.proof))
      simpa only [List.append_assoc] using res

def startNode : Node := (some 0,[],[])

theorem identity_germ_grammar (hp : P.Valid σ) (hs : P.ray.Valid s) (w : List T) :
    P.grammar.Derives startNode w ↔ s 0 ∈ identityLocus (eval σ w) := by
  let x := liftBase (s 0)
  have he : s 0 ∈ identityLocus (eval σ w) ↔ eval σ w • x = x := by
    rw [mem_identityLocus_iff_fixed_and_zero,LiftedVertex.ext_iff,
      lifted_smul_ray,lifted_smul_height]
    simp [x,liftBase]
  rw [he]
  constructor
  · intro h
    simpa [startNode] using sound hp hs h x (by simp [Match,startNode,x,liftBase])
  · intro h
    have hr := path hp w x
    rw [inv_fixed_lift h] at hr
    obtain ⟨a,z,u,v,d,e,rfl⟩ := hr
    exact close_arms hs hs.start rfl d e
  where
    inv_fixed_lift {g : V} {y : LiftedVertex} (h : g • y = y) : g⁻¹ • y = y := by
      simpa using (congrArg (fun z : LiftedVertex => g⁻¹ • z) h).symm

end Program
end Trichotomy.Algorithm
