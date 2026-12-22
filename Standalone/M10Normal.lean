import M10LoopRules

/-! Return-path normalization. An arbitrary path has a descending arm and
an ascending arm, with balanced subpaths at the intervening vertices. -/
namespace Trichotomy.Algorithm.Program
variable {T : Type} (P : Program T)

structure Flat (p q : Word) (w : List T) : Prop where
  left : p.length ≤ P.depth
  right : q.length ≤ P.depth
  proof : P.D none p q w

inductive Down : Word → LiftedVertex → Word → LiftedVertex → List T → Prop
  | nil {p x} : Down p x p x []
  | step {p r q x z u v} : P.Flat p r u →
      Down (r ++ [x.ray 0]) (liftParent x) q z v → Down p x q z (u ++ v)

inductive Up : Word → LiftedVertex → Word → LiftedVertex → List T → Prop
  | flat {p x q w} : P.Flat p q w → Up p x q x w
  | step {p z r x q u v} : Up p z (r ++ [x.ray 0]) (liftParent x) u →
      P.Flat r q v → Up p z q x (u ++ v)

def Reach (p : Word) (x : LiftedVertex) (q : Word) (y : LiftedVertex) (w : List T) : Prop :=
  ∃ r z u v, P.Down p x r z u ∧ P.Up r z q y v ∧ u ++ v = w

variable {P} {p q r a : Word} {x y z : LiftedVertex} {w u v : List T}

theorem Flat.trans (h : P.Flat p q u) (k : P.Flat q r v) : P.Flat p r (u ++ v) :=
  ⟨h.left,k.right,P.join List.mem_cons_self h.left h.right k.right h.proof k.proof⟩

theorem Down.height (h : P.Down p x q y w) : y.height ≤ x.height := by
  induction h with
  | nil => exact le_rfl
  | step _ _ ih => exact le_trans ih (liftParent_height_lt _).le

theorem Up.height (h : P.Up p x q y w) : x.height ≤ y.height := by
  induction h with
  | flat => exact le_rfl
  | step _ _ ih => exact le_trans ih (liftParent_height_lt _).le

theorem Down.more (h : P.Down p x q y u) (k : P.Flat q r v) :
    P.Down p x (r ++ [y.ray 0]) (liftParent y) (u ++ v) := by
  induction h with
  | nil => simpa using (Down.step k (Down.nil (x := liftParent _) (p := r ++ [_])))
  | step f _ ih => rw [List.append_assoc]; exact .step f (ih k)

theorem Up.more (h : P.Up p x q y u) (k : P.Flat q r v) : P.Up p x r y (u ++ v) := by
  cases h with
  | flat f => exact .flat (f.trans k)
  | step h f => rw [List.append_assoc]; exact .step h (f.trans k)

theorem Reach.start (x : LiftedVertex) : P.Reach [] x [] x [] :=
  ⟨[],x,[],[],.nil,.flat ⟨Nat.zero_le _,Nat.zero_le _,P.refl (Nat.zero_le _)⟩,rfl⟩

theorem Reach.flat (h : P.Reach p x q y u) (k : P.Flat q r v) : P.Reach p x r y (u ++ v) := by
  obtain ⟨a,z,w,t,d,e,rfl⟩ := h
  exact ⟨a,z,w,t ++ v,d,e.more k,(List.append_assoc ..).symm⟩

theorem Reach.up (h : P.Reach p x (q ++ [y.ray 0]) (liftParent y) w)
    (hq : q.length ≤ P.depth) : P.Reach p x q y w := by
  obtain ⟨a,z,u,v,d,e,rfl⟩ := h
  exact ⟨a,z,u,v ++ [],d,.step e ⟨hq,hq,P.refl hq⟩,by simp⟩

theorem Up.right (h : P.Up p x q y w) : q.length ≤ P.depth := by
  cases h with
  | flat f => exact f.right
  | step _ f => exact f.right

theorem Reach.down (h : P.Reach p x q y w) (hq : (q ++ [y.ray 0]).length ≤ P.depth) :
    P.Reach p x (q ++ [y.ray 0]) (liftParent y) w := by
  obtain ⟨a,z,u,v,d,e,rfl⟩ := h
  cases e with
  | flat f =>
    exact ⟨_,_,_,[],d.more f,.flat ⟨hq,hq,P.refl hq⟩,List.append_nil _⟩
  | @step r _ _ t l e f =>
    have hr : (r ++ [y.ray 0]).length ≤ P.depth := Up.right e
    have g : P.Flat (r ++ [y.ray 0]) (q ++ [y.ray 0]) l :=
      ⟨hr,hq,P.lift f.left f.right _ f.proof⟩
    exact ⟨_,_,_,_,d,e.more g,rfl⟩

theorem Reach.strip {s : Word} (h : P.Reach p x q (liftPrefix s y) w)
    (hs : (q ++ s).length ≤ P.depth) : P.Reach p x (q ++ s) y w := by
  induction s generalizing q with
  | nil => simpa using h
  | cons b s ih =>
    rw [liftPrefix_cons] at h
    have he : (liftChild b (liftPrefix s y)).ray 0 = b := by
      simp [liftChild,← PiNat.headTail_eq_prependWord]
    have hb : (q ++ [(liftChild b (liftPrefix s y)).ray 0]).length ≤ P.depth := by
      simp only [List.length_append,List.length_cons,List.length_nil] at hs ⊢
      omega
    have h' := h.down hb
    rw [he,liftParent_child] at h'
    simpa using ih h' (by simpa using hs)

theorem Reach.restore {s : Word} (h : P.Reach p x (q ++ s) y w)
    (hs : (q ++ s).length ≤ P.depth) : P.Reach p x q (liftPrefix s y) w := by
  induction s generalizing q with
  | nil => simpa using h
  | cons b s ih =>
    rw [liftPrefix_cons]
    apply Reach.up
    · have he : (liftChild b (liftPrefix s y)).ray 0 = b := by
        simp [liftChild,← PiNat.headTail_eq_prependWord]
      rw [he,liftParent_child]
      exact ih (q := q ++ [b]) (by simpa using h) (by simpa using hs)
    · simp only [List.length_append] at hs
      omega

end Trichotomy.Algorithm.Program
