import FReal.Shared.RegularTreeMap
import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! Locally finite tight cut machinery for the remaining M8c bridge.
An oriented tight cut is encoded by one side U; every crossing edge
is counted once, from U to its complement. -/
namespace ThompsonLean
open Set SimpleGraph

def orientedCut {A : Type*} (Q : SimpleGraph A) (U : Set A) : Set (A × A) :=
  {e | Q.Adj e.1 e.2 ∧ e.1 ∈ U ∧ e.2 ∉ U}

def TightSide {A : Type*} (Q : SimpleGraph A) (U : Set A) : Prop :=
  (Q.induce U).Preconnected ∧ (Q.induce Uᶜ).Preconnected

def tightSidesThrough {A : Type*} (Q : SimpleGraph A) (u v : A) (k : ℕ) : Set (Set A) :=
  {U | TightSide Q U ∧ u ∈ U ∧ v ∉ U ∧ (orientedCut Q U).Finite ∧
    (orientedCut Q U).ncard ≤ k}

/-- Deleting a crossing edge preserves connectivity of the two induced sides. -/
theorem tightSide_delete_crossing {A : Type*} {Q : SimpleGraph A}
    {U : Set A} (hU : TightSide Q U) {u v : A} (hu : u ∈ U) (hv : v ∉ U) :
    TightSide (Q.deleteEdges {s(u,v)}) U := by
  have H (W : Set A) (hW : ¬ (u ∈ W ∧ v ∈ W)) :
      (Q.deleteEdges {s(u,v)}).induce W = Q.induce W := by
    ext a b
    change (Q.deleteEdges {s(u,v)}).Adj a.val b.val ↔ Q.Adj a.val b.val
    rw [deleteEdges_adj]
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    simp only [mem_singleton_iff,Sym2.eq_iff]
    rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact hW ⟨ha ▸ a.property,hb ▸ b.property⟩
    · exact hW ⟨hb ▸ b.property,ha ▸ a.property⟩
  exact ⟨H U (fun h => hv h.2) ▸ hU.1,H Uᶜ (fun h => h.1 hu) ▸ hU.2⟩

theorem orientedCut_delete_crossing {A : Type*} {Q : SimpleGraph A}
    {U : Set A} {u v : A} (_hu : u ∈ U) (hv : v ∉ U) :
    orientedCut (Q.deleteEdges {s(u,v)}) U = orientedCut Q U \ {(u,v)} := by
  ext e
  rcases e with ⟨a,b⟩
  simp only [orientedCut,mem_ofPred_eq,deleteEdges_adj,mem_singleton_iff,Sym2.eq_iff,
    mem_sdiff,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h,hn⟩,ha,hb⟩
    exact ⟨⟨h,ha,hb⟩,fun he => hn (Or.inl he)⟩
  · rintro ⟨⟨h,ha,hb⟩,hn⟩
    exact ⟨⟨h,fun he => he.elim hn (fun h' => hv (h'.1 ▸ ha))⟩,ha,hb⟩

theorem tightSide_reachable {A : Type*} {Q : SimpleGraph A} {U : Set A}
    (hU : (Q.induce U).Preconnected) {a b : A} (ha : a ∈ U) (hb : b ∈ U) :
    Q.Reachable a b := by
  obtain ⟨p⟩ := hU ⟨a,ha⟩ ⟨b,hb⟩
  exact ⟨p.map ⟨Subtype.val,fun h => h⟩⟩

/-- A walk between opposite sides traverses an oriented crossing edge
whose endpoints both occur in its support. -/
theorem walk_crosses_orientedCut {A : Type*} {Q : SimpleGraph A} {U : Set A}
    {a b : A} (p : Q.Walk a b) (ha : a ∈ U) (hb : b ∉ U) :
    ∃ c d : A, c ∈ p.support ∧ d ∈ p.support ∧ (c,d) ∈ orientedCut Q U := by
  classical
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons a z b he p ih =>
    by_cases hz : z ∈ U
    · obtain ⟨c,d,hc,hd,hcd⟩ := ih hz hb
      exact ⟨c,d,by simp [hc],by simp [hd],hcd⟩
    · exact ⟨a,z,by simp,by simp,he,ha,hz⟩

/-- For any fixed oriented edge, only finitely many oriented tight cuts
of size at most k pass through it. The theorem needs no transitivity,
local finiteness, or connectedness hypothesis on Q. -/
theorem finite_tightSidesThrough {A : Type*} (k : ℕ) :
    ∀ (Q : SimpleGraph A) (u v : A), Q.Adj u v → (tightSidesThrough Q u v k).Finite := by
  classical
  induction k with
  | zero =>
    intro Q u v he
    have hh : tightSidesThrough Q u v 0 = ∅ := by
      ext U
      constructor
      · rintro ⟨hU,hu,hv,hfin,hcard⟩
        have hne : (orientedCut Q U).Nonempty := ⟨(u,v),he,hu,hv⟩
        have hpos := (Set.ncard_pos hfin).mpr hne
        omega
      · exact False.elim
    rw [hh]; exact finite_empty
  | succ k ih =>
    intro Q u v he
    let R := Q.deleteEdges {s(u,v)}
    by_cases hr : R.Reachable u v
    · obtain ⟨p⟩ := hr
      let F := p.support.toFinset ×ˢ p.support.toFinset
      have hfin : (⋃ e ∈ (↑F : Set (A × A)),
          if R.Adj e.1 e.2 then tightSidesThrough R e.1 e.2 k else ∅).Finite := by
        apply (Finset.finite_toSet F).biUnion
        intro e _
        split
        · exact ih R e.1 e.2 ‹_›
        · exact finite_empty
      apply hfin.subset
      intro U hU
      rcases hU with ⟨hT,hu,hv,hf,hcard⟩
      obtain ⟨a,b,ha,hb,hab⟩ := walk_crosses_orientedCut p hu hv
      have he' : R.Adj a b := hab.1
      refine mem_iUnion.mpr ⟨(a,b),mem_iUnion.mpr ⟨by
        change (a,b) ∈ F
        simp [F,ha,hb],?_⟩⟩
      simp only [he',ite_true]
      refine ⟨tightSide_delete_crossing hT hu hv,hab.2.1,hab.2.2,?_⟩
      rw [orientedCut_delete_crossing hu hv]
      have hsub : orientedCut Q U \ {(u,v)} ⊆ orientedCut Q U := sdiff_subset
      refine ⟨hf.subset hsub,?_⟩
      have hmem : (u,v) ∈ orientedCut Q U := ⟨he,hu,hv⟩
      have hlt : (orientedCut Q U \ {(u,v)}).ncard < (orientedCut Q U).ncard :=
        Set.ncard_lt_ncard (ssubset_of_subset_of_ne hsub (by
          intro h; exact (show (u,v) ∉ orientedCut Q U \ {(u,v)} by simp) (h.symm ▸ hmem))) hf
      omega
    · apply (finite_singleton {a : A | R.Reachable u a}).subset
      intro U hU
      rcases hU with ⟨hT,hu,hv,_,_⟩
      have hTR := tightSide_delete_crossing hT hu hv
      change U = {a : A | R.Reachable u a}
      ext a
      constructor
      · intro ha
        exact tightSide_reachable hTR.1 hu ha
      · intro ha
        by_contra hn
        exact hr (ha.trans (tightSide_reachable hTR.2 hn hv))

/-- The endpoint set of an oriented cut. -/
def cutBoundary {A : Type*} (Q : SimpleGraph A) (U : Set A) : Set A :=
  Prod.fst '' orientedCut Q U ∪ Prod.snd '' orientedCut Q U

theorem finite_cutBoundary {A : Type*} {Q : SimpleGraph A} {U : Set A}
    (h : (orientedCut Q U).Finite) : (cutBoundary Q U).Finite :=
  (h.image Prod.fst).union (h.image Prod.snd)

theorem tightSide_iso {A B : Type*} {Q : SimpleGraph A} {R : SimpleGraph B}
    (e : Q ≃g R) {U : Set A} (h : TightSide Q U) :
    TightSide R (e.symm ⁻¹' U) := by
  have H (W : Set A) (hW : (Q.induce W).Preconnected) :
      (R.induce (e.symm ⁻¹' W)).Preconnected := by
    intro a b
    obtain ⟨p⟩ := hW ⟨e.symm a.val,a.property⟩ ⟨e.symm b.val,b.property⟩
    let j : Q.induce W →g R.induce (e.symm ⁻¹' W) :=
      ⟨fun z => ⟨e z.val,by change e.symm (e z.val) ∈ W; rw [e.symm_apply_apply]; exact z.property⟩,
        fun he => e.map_rel_iff.mpr he⟩
    exact ⟨(p.map j).copy (Subtype.ext (e.apply_symm_apply a.val))
      (Subtype.ext (e.apply_symm_apply b.val))⟩
  exact ⟨H U h.1,H Uᶜ h.2⟩

theorem orientedCut_iso {A B : Type*} {Q : SimpleGraph A} {R : SimpleGraph B}
    (e : Q ≃g R) {U : Set A} (h : (orientedCut Q U).Finite) :
    (orientedCut R (e.symm ⁻¹' U)).Finite ∧
      (orientedCut R (e.symm ⁻¹' U)).ncard ≤ (orientedCut Q U).ncard := by
  let j : B × B → A × A := fun ab => (e.symm ab.1,e.symm ab.2)
  have hj : Function.Injective j := fun a b he =>
    Prod.ext (e.symm.injective (congrArg Prod.fst he)) (e.symm.injective (congrArg Prod.snd he))
  have hs : orientedCut R (e.symm ⁻¹' U) ⊆ j ⁻¹' orientedCut Q U := by
    rintro ⟨a,b⟩ ⟨hab,ha,hb⟩
    exact ⟨e.symm.map_rel_iff.mpr hab,ha,hb⟩
  exact ⟨(h.preimage hj.injOn).subset hs,
    Set.ncard_le_ncard_of_injOn j (fun _ hx => hs hx) hj.injOn h⟩

theorem cutBoundary_iso_mem {A B : Type*} {Q : SimpleGraph A} {R : SimpleGraph B}
    (e : Q ≃g R) {U : Set A} {z : A} (hz : z ∈ cutBoundary Q U) :
    e z ∈ cutBoundary R (e.symm ⁻¹' U) := by
  rcases hz with ⟨⟨a,b⟩,⟨hab,ha,hb⟩,rfl⟩ | ⟨⟨a,b⟩,⟨hab,ha,hb⟩,rfl⟩
  · exact Or.inl ⟨(e a,e b),⟨e.map_rel_iff.mpr hab,by simpa,by simpa⟩,rfl⟩
  · exact Or.inr ⟨(e a,e b),⟨e.map_rel_iff.mpr hab,by simpa,by simpa⟩,rfl⟩

/-- Uniform tight-cut radius for vertex-transitive locally finite graphs.
This is the compactness input needed to turn small cardinality cuts
into geographically bounded cuts. -/
theorem exists_uniform_tightCut_radius {A : Type*} {Q : SimpleGraph A}
    (r : A) (hfin : (Q.neighborSet r).Finite)
    (htrans : ∀ a : A, ∃ e : Q ≃g Q, e a = r) (k : ℕ) :
    ∃ D : ℕ, ∀ U ∈ {U : Set A | TightSide Q U ∧ (orientedCut Q U).Finite ∧
        (orientedCut Q U).ncard ≤ k}, ∀ a b : A,
        (a,b) ∈ orientedCut Q U → ∀ z ∈ cutBoundary Q U, Q.dist a z ≤ D := by
  classical
  let F : Set (Set A) := ⋃ v ∈ Q.neighborSet r, tightSidesThrough Q r v k
  have hF : F.Finite := hfin.biUnion (fun v hv => finite_tightSidesThrough k Q r v hv)
  let W : Set A := ⋃ U ∈ F, cutBoundary Q U
  have hW : W.Finite := hF.biUnion (fun U hU => by
    obtain ⟨v,hv⟩ := mem_iUnion.mp hU
    obtain ⟨_,hcut⟩ := mem_iUnion.mp hv
    exact finite_cutBoundary hcut.2.2.2.1)
  obtain ⟨D,hD⟩ := (hW.image (Q.dist r)).bddAbove
  refine ⟨D,?_⟩
  intro U hU a b hab z hz
  obtain ⟨e,he⟩ := htrans a
  let U' := e.symm ⁻¹' U
  have heab : Q.Adj r (e b) := he ▸ e.map_rel_iff.mpr hab.1
  have hnew := orientedCut_iso e hU.2.1
  have hUF : U' ∈ F := by
    refine mem_iUnion.mpr ⟨e b,mem_iUnion.mpr ⟨heab,?_⟩⟩
    refine ⟨tightSide_iso e hU.1,?_,?_,hnew.1,hnew.2.trans hU.2.2⟩
    · change e.symm r ∈ U
      rw [← he,e.symm_apply_apply]
      exact hab.2.1
    · change e.symm (e b) ∉ U
      simpa using hab.2.2
  have hzW : e z ∈ W := mem_iUnion.mpr ⟨U',mem_iUnion.mpr ⟨hUF,cutBoundary_iso_mem e hz⟩⟩
  have hd := hD (mem_image_of_mem (Q.dist r) hzW)
  rwa [← he,e.dist_eq] at hd

theorem rightCayley_uniform_tightCut_radius {G : Type*} [Group G] {S : Set G}
    (hS : S.Finite) (k : ℕ) :
    ∃ D : ℕ, ∀ U ∈ {U : Set G | TightSide (rightCayley S) U ∧
      (orientedCut (rightCayley S) U).Finite ∧ (orientedCut (rightCayley S) U).ncard ≤ k},
      ∀ a b : G, (a,b) ∈ orientedCut (rightCayley S) U →
        ∀ z ∈ cutBoundary (rightCayley S) U, (rightCayley S).dist a z ≤ D :=
  exists_uniform_tightCut_radius 1 (finite_neighborSet_rightCayley hS 1)
    (fun a => ⟨rightCayleyMulRightIso S a⁻¹,by simp⟩) k

end ThompsonLean
