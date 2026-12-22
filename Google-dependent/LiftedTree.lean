import NeutralHeight
import PaperLib.Topology.Instances.CantorSpace
import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! M8a. The lifted action is an action on a set, *not* on a graph.
Its regular orbit map lands in one component of an ambient trivalent forest. -/
namespace Trichotomy
open Set SimpleGraph
open scoped Pointwise

/-- A graph with one distinguished parent per vertex and a strictly
decreasing integer height along parent edges. -/
def parentGraph {A : Type*} (p : A → A) (height : A → ℤ)
    (hp : ∀ a, height (p a) < height a) : SimpleGraph A where
  Adj a b := p a = b ∨ p b = a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with h | h <;> exact (lt_irrefl _) (h ▸ hp a)⟩

/-- A parent graph is a forest: rotate a putative cycle to a vertex of
maximal height. Its first and last neighbors would both be its parent. -/
theorem parentGraph_isAcyclic {A : Type*} (p : A → A) (height : A → ℤ)
    (hp : ∀ a, height (p a) < height a) : (parentGraph p height hp).IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image c.support.toFinset height
    ⟨v,List.mem_toFinset.mpr c.start_mem_support⟩
  have hw' : w ∈ c.support := List.mem_toFinset.mp hw
  let q := c.rotate w hw'
  have hq : q.IsCycle := hc.rotate hw'
  have h₁ : height q.snd ≤ height w :=
    hmax _ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff w hw').mp (q.getVert_mem_support 1)))
  have h₂ : height q.penultimate ≤ height w :=
    hmax _ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff w hw').mp (q.getVert_mem_support _)))
  have hpar (z : A) (hz : (parentGraph p height hp).Adj w z) (hle : height z ≤ height w) :
      z = p w := by
    rcases hz with h | h
    · exact h.symm
    · have hh := hp z
      rw [h] at hh
      omega
  exact hq.snd_ne_penultimate ((hpar _ (q.adj_snd hq.not_nil) h₁).trans
    (hpar _ (q.adj_penultimate hq.not_nil).symm h₂).symm)

@[ext] structure LiftedVertex where
  ray : Cantor
  height : ℤ

def liftParent (v : LiftedVertex) : LiftedVertex :=
  ⟨PiNat.shift v.ray,v.height-1⟩

def liftChild (b : Bool) (v : LiftedVertex) : LiftedVertex :=
  ⟨PiNat.prependWord [b] v.ray,v.height+1⟩

theorem liftParent_height_lt (v : LiftedVertex) : (liftParent v).height < v.height := by
  change v.height-1 < v.height
  omega

@[simp] theorem liftParent_child (b : Bool) (v : LiftedVertex) :
    liftParent (liftChild b v) = v := by
  ext
  · exact congrFun (PiNat.shift_prependWord_singleton b v.ray) _
  · simp [liftParent,liftChild]

@[simp] theorem liftChild_head_parent (v : LiftedVertex) :
    liftChild (v.ray 0) (liftParent v) = v := by
  apply LiftedVertex.ext
  · change PiNat.prependWord [v.ray 0] (PiNat.shift v.ray) = v.ray
    rw [← PiNat.headTail_eq_prependWord,PiNat.headTail_zero_shift]
  · simp [liftParent,liftChild]

theorem liftChild_injective (v : LiftedVertex) : Function.Injective (fun b => liftChild b v) := by
  intro b c h
  have hh := congrArg (fun z : LiftedVertex => z.ray 0) h
  simpa [liftChild,← PiNat.headTail_eq_prependWord] using hh

def liftedForest : SimpleGraph LiftedVertex := parentGraph liftParent LiftedVertex.height liftParent_height_lt

theorem liftedForest_isAcyclic : liftedForest.IsAcyclic :=
  parentGraph_isAcyclic _ _ _

theorem liftedForest_component_isTree (C : liftedForest.ConnectedComponent) :
    C.toSimpleGraph.IsTree :=
  ⟨C.connected_toSimpleGraph,liftedForest_isAcyclic.induce C.supp⟩

theorem liftedForest_adj_iff (v w : LiftedVertex) :
    liftedForest.Adj v w ↔ w = liftParent v ∨ ∃ b : Bool, w = liftChild b v := by
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨w.ray 0,by rw [← h,liftChild_head_parent]⟩
  · rintro (rfl | ⟨b,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (liftParent_child b v)

theorem liftedForest_neighborSet (v : LiftedVertex) :
    liftedForest.neighborSet v = {liftParent v,liftChild false v,liftChild true v} := by
  ext w
  rw [mem_neighborSet,liftedForest_adj_iff]
  simp only [mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro (h | ⟨b,h⟩)
    · exact Or.inl h
    · cases b <;> simp [h]
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨false,h⟩
    · exact Or.inr ⟨true,h⟩

theorem liftedForest_finite_neighbors (v : LiftedVertex) :
    (liftedForest.neighborSet v).Finite := by
  rw [liftedForest_neighborSet]
  exact ((Set.finite_singleton _).insert _).insert _

noncomputable instance liftedForest_locallyFinite : liftedForest.LocallyFinite :=
  fun v => (liftedForest_finite_neighbors v).fintype

theorem liftParent_ne_child (v : LiftedVertex) (b : Bool) : liftParent v ≠ liftChild b v := by
  intro h
  have hh := congrArg LiftedVertex.height h
  change v.height-1 = v.height+1 at hh
  omega

theorem liftedForest_degree (v : LiftedVertex) : liftedForest.degree v = 3 := by
  classical
  rw [← SimpleGraph.ncard_neighborSet,liftedForest_neighborSet]
  rw [Set.ncard_insert_of_notMem,Set.ncard_insert_of_notMem,Set.ncard_singleton]
  · simpa only [mem_singleton_iff] using
      (fun he => Bool.false_ne_true (liftChild_injective v he) : liftChild false v ≠ liftChild true v)
  · simp only [mem_insert_iff,mem_singleton_iff,not_or]
    exact ⟨liftParent_ne_child v false,liftParent_ne_child v true⟩

/-- Iterated prefixing, with the height changed by the length of the word. -/
def liftPrefix (u : Word) (v : LiftedVertex) : LiftedVertex :=
  ⟨PiNat.prependWord u v.ray,v.height+u.length⟩

@[simp] theorem liftPrefix_nil (v : LiftedVertex) : liftPrefix [] v = v := by
  cases v
  simp [liftPrefix]

theorem liftPrefix_cons (b : Bool) (u : Word) (v : LiftedVertex) :
    liftPrefix (b::u) v = liftChild b (liftPrefix u v) := by
  apply LiftedVertex.ext
  · exact PiNat.prependWord_append [b] u v.ray
  · simp [liftPrefix,liftChild,List.length_cons,Nat.cast_succ,add_assoc]

theorem liftPrefix_walk (u : Word) (v : LiftedVertex) :
    ∃ p : liftedForest.Walk v (liftPrefix u v), p.length = u.length := by
  induction u with
  | nil =>
    exact ⟨(SimpleGraph.Walk.nil : liftedForest.Walk v v).copy rfl (liftPrefix_nil v).symm, by simp⟩
  | cons b u ih =>
    obtain ⟨p,hp⟩ := ih
    rw [liftPrefix_cons]
    have ha : liftedForest.Adj (liftPrefix u v) (liftChild b (liftPrefix u v)) :=
      (liftedForest_adj_iff _ _).mpr (Or.inr ⟨b,rfl⟩)
    exact ⟨p.concat ha,by simp [hp]⟩

/-- The cocycle action. This instance says nothing about preserving edges. -/
noncomputable instance liftedMulAction : MulAction V LiftedVertex where
  smul g v := ⟨g • v.ray,v.height+displacement g v.ray⟩
  one_smul v := by
    apply LiftedVertex.ext
    · change (1 : V) • v.ray = v.ray
      simp
    · change v.height+displacement 1 v.ray = v.height
      simp
  mul_smul g h v := by
    apply LiftedVertex.ext
    · exact mul_smul g h v.ray
    · change v.height+displacement (g*h) v.ray =
        v.height+displacement h v.ray+displacement g (h • v.ray)
      rw [displacement_mul]
      omega

@[simp] theorem lifted_smul_ray (g : V) (v : LiftedVertex) : (g • v).ray = g • v.ray := rfl
@[simp] theorem lifted_smul_height (g : V) (v : LiftedVertex) :
    (g • v).height = v.height+displacement g v.ray := rfl

def liftBase (x : Cantor) : LiftedVertex := ⟨x,0⟩

theorem lifted_stabilizer_eq (G : Subgroup V) (x : Cantor) :
    MulAction.stabilizer G (liftBase x) = germKernel G x := by
  ext g
  rw [MulAction.mem_stabilizer_iff,mem_germKernel,mem_identityLocus_iff_fixed_and_zero]
  constructor
  · intro h
    have hh := congrArg LiftedVertex.height h
    change 0+displacement (g : V) x = 0 at hh
    exact ⟨congrArg LiftedVertex.ray h,by omega⟩
  · rintro ⟨hf,hd⟩
    apply LiftedVertex.ext
    · exact hf
    · change 0+displacement (g : V) x = 0
      omega

noncomputable def liftOrbitMap (G : Subgroup V) (x : Cantor) (g : G) : LiftedVertex :=
  g • liftBase x

theorem liftOrbitMap_formula (G : Subgroup V) (x : Cantor) (g : G) :
    liftOrbitMap G x g = ⟨(g : V) • x,displacement (g : V) x⟩ := by
  change LiftedVertex.mk _ (0+_) = _
  simp [liftBase]

/-- For any group action, a nonempty fibre of the orbit map is a translate
of the point stabilizer. -/
def orbitFiberEquivStabilizer {H A : Type*} [Group H] [MulAction H A] (x : A) (g : H) :
    {h : H // h • x = g • x} ≃ MulAction.stabilizer H x where
  toFun h := ⟨g⁻¹*h,by
    rw [MulAction.mem_stabilizer_iff,mul_smul,h.property,inv_smul_smul]⟩
  invFun h := ⟨g*h,by
    rw [mul_smul,MulAction.mem_stabilizer_iff.mp h.property]⟩
  left_inv h := by ext; simp
  right_inv h := by ext; simp

noncomputable def liftOrbitMap_fiber_equiv (G : Subgroup V) (x : Cantor) (g : G) :
    {h : G // liftOrbitMap G x h = liftOrbitMap G x g} ≃ germKernel G x :=
  (orbitFiberEquivStabilizer (liftBase x) g).trans (Equiv.cast (congrArg
    (fun P : Subgroup G => ↥P) (lifted_stabilizer_eq G x)))

theorem liftOrbitMap_fibers (G : Subgroup V) (x : Cantor)
    (hk : Finite (germKernel G x)) (v : LiftedVertex) :
    ({g : G | liftOrbitMap G x g = v} : Set G).Finite ∧
      ({g : G | liftOrbitMap G x g = v} : Set G).ncard ≤ Nat.card (germKernel G x) := by
  classical
  by_cases hv : v ∈ range (liftOrbitMap G x)
  · obtain ⟨g,rfl⟩ := hv
    let _ := hk
    let e := liftOrbitMap_fiber_equiv G x g
    have hfin : Finite {h : G // liftOrbitMap G x h = liftOrbitMap G x g} :=
      Finite.of_equiv _ e.symm
    exact ⟨Set.toFinite _,(Nat.card_congr e).le⟩
  · have he : {g : G | liftOrbitMap G x g = v} = ∅ := by
      ext g
      exact ⟨fun h => False.elim (hv ⟨g,h⟩),False.elim⟩
    simp [he]

/-- Every branch gives an ambient walk, deleting and then adding prefixes. -/
theorem branch_lifted_walk {g : V} {u w : Word} (hbr : Branch g u w)
    {v : LiftedVertex} (hv : v.ray ∈ PiNat.wordCylinder u) :
    ∃ p : liftedForest.Walk v (g • v), p.length = u.length+w.length := by
  obtain ⟨ξ,hξ⟩ := hv
  let a : LiftedVertex := ⟨ξ,v.height-u.length⟩
  have he : liftPrefix u a = v := by
    apply LiftedVertex.ext
    · exact hξ
    · simp [liftPrefix,a]
  have he' : liftPrefix w a = g • v := by
    apply LiftedVertex.ext
    · change PiNat.prependWord w ξ = g • v.ray
      rw [← hξ,hbr]
    · change v.height-u.length+w.length = v.height+displacement g v.ray
      rw [hbr.displacement_eq (hξ ▸ PiNat.prependWord_mem_wordCylinder u ξ),branchChange]
      omega
  obtain ⟨p,hp⟩ := liftPrefix_walk u a
  obtain ⟨q,hq⟩ := liftPrefix_walk w a
  exact ⟨(p.reverse.append q).copy he he',by simp [hp,hq]⟩

/-- A common branch length sum bound for all generators. -/
def BranchSumBound (g : V) (L : ℕ) : Prop :=
  ∀ x : Cantor, ∃ u v : Word, Branch g u v ∧ x ∈ PiNat.wordCylinder u ∧ u.length+v.length ≤ L

theorem tableBound_branchSumBound {g : V} {L : ℕ} (h : TableBound g L) : BranchSumBound g (2*L) := by
  intro x
  obtain ⟨u,v,hu,hx,hl,hr⟩ := h x
  exact ⟨u,v,hu,hx,by omega⟩

theorem branchSumBound_lifted_walk {g : V} {L : ℕ} (h : BranchSumBound g L)
    (v : LiftedVertex) : ∃ p : liftedForest.Walk v (g • v), p.length ≤ L := by
  obtain ⟨u,w,hbr,hm,hl⟩ := h v.ray
  obtain ⟨p,hp⟩ := branch_lifted_walk hbr hm
  exact ⟨p,hp ▸ hl⟩

theorem liftOrbitMap_edge_walk {G : Subgroup V} {S : Set G} {L : ℕ}
    (hL : ∀ s ∈ S, BranchSumBound (s : V) L) (x : Cantor)
    {g h : G} (he : (SimpleGraph.rightCayley S).Adj g h) :
    ∃ p : liftedForest.Walk (liftOrbitMap G x g) (liftOrbitMap G x h), p.length ≤ L := by
  obtain ⟨_,s,hs,rfl | rfl⟩ := SimpleGraph.rightCayley_adj.mp he
  · obtain ⟨p,hp⟩ := branchSumBound_lifted_walk (hL s hs) (liftOrbitMap G x g)
    have hh : liftOrbitMap G x (s*g) = (s : V) • liftOrbitMap G x g :=
      mul_smul s g (liftBase x)
    exact ⟨p.copy rfl hh.symm,by simpa⟩
  · obtain ⟨p,hp⟩ := branchSumBound_lifted_walk (hL s hs) (liftOrbitMap G x h)
    have hh : liftOrbitMap G x (s*h) = (s : V) • liftOrbitMap G x h :=
      mul_smul s h (liftBase x)
    exact ⟨p.reverse.copy hh.symm rfl,by simpa⟩

theorem exists_finite_symmetric_branchGenerators {G : Subgroup V} (hG : G.FG) :
    ∃ S : Set G, S.Finite ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤ ∧
      ∃ L : ℕ, 0 < L ∧ ∀ s ∈ S, BranchSumBound (s : V) L := by
  classical
  have hFG := (Group.fg_iff_subgroup_fg G).mpr hG
  obtain ⟨T,hT,hfin⟩ := Group.fg_iff.mp hFG
  let S := T ∪ T⁻¹
  have hS : S.Finite := hfin.union hfin.inv
  refine ⟨S,hS,by simp [S,union_comm],top_unique (hT ▸ Subgroup.closure_mono subset_union_left),?_⟩
  choose L hL using fun s : G => exists_tableBound (s : V)
  obtain ⟨M,hM⟩ := (hS.image L).bddAbove
  refine ⟨2*(max 1 M),by omega,fun s hs => tableBound_branchSumBound ((hL s).mono ?_)⟩
  exact (hM (mem_image_of_mem L hs)).trans (le_max_right 1 M)

theorem liftOrbitMap_image_one_component {G : Subgroup V} {S : Set G} {L : ℕ}
    (hGen : Subgroup.closure S = ⊤) (hL : ∀ s ∈ S, BranchSumBound (s : V) L) (x : Cantor) :
    ∀ g : G, liftedForest.Reachable (liftOrbitMap G x 1) (liftOrbitMap G x g) := by
  intro g
  obtain ⟨p⟩ := (SimpleGraph.connected_rightCayley_of_closure_eq_top hGen).preconnected 1 g
  have hpath {u v : G} (q : (SimpleGraph.rightCayley S).Walk u v) :
      liftedForest.Reachable (liftOrbitMap G x u) (liftOrbitMap G x v) := by
    induction q with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h q ih =>
      obtain ⟨r,_⟩ := liftOrbitMap_edge_walk hL x h
      exact r.reachable.trans ih
  exact hpath p

end Trichotomy
