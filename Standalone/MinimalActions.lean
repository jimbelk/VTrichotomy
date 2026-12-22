import TupleDynamics
import EndpointBasins

namespace Trichotomy
open Set Filter
open scoped Pointwise Topology

/-- A nonempty closed invariant set on which every orbit is dense. -/
structure MinimalAction (H : Type*) [Group H] {X : Type*} [TopologicalSpace X]
    [MulAction H X] (Y : Set X) : Prop where
  closed : IsClosed Y
  nonempty : Y.Nonempty
  invariant : InvariantSet H Y
  dense : ∀ x ∈ Y, closure (MulAction.orbit H x) = Y

theorem exists_minimalAction {H X : Type*} [Group H] [MulAction H X]
    [TopologicalSpace X] [CompactSpace X] [ContinuousConstSMul H X]
    {Y : Set X} (hY : IsClosed Y) (hne : Y.Nonempty) (hI : InvariantSet H Y) :
    ∃ B ⊆ Y, MinimalAction H B := by
  let S := {B : Set X | B ⊆ Y ∧ B.Nonempty ∧ IsClosed B ∧ InvariantSet H B}
  obtain ⟨B,hB⟩ := zorn_superset S (fun C hCS hchain => by
    by_cases hneC : C.Nonempty
    · let _ : Nonempty C := hneC.to_subtype
      refine ⟨⋂₀ C,⟨?_,?_,?_,?_⟩,?_⟩
      · obtain ⟨A,hA⟩ := hneC
        exact (sInter_subset_of_mem hA).trans (hCS hA).1
      · apply IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        · intro A hA B hB
          rcases hchain.total hA hB with hab | hba
          · exact ⟨A,hA,Subset.rfl,hab⟩
          · exact ⟨B,hB,hba,Subset.rfl⟩
        · exact fun A hA => (hCS hA).2.1
        · exact fun A hA => (hCS hA).2.2.1.isCompact
        · exact fun A hA => (hCS hA).2.2.1
      · exact isClosed_sInter fun A hA => (hCS hA).2.2.1
      · intro g x hx
        exact mem_sInter.mpr fun A hA => (hCS hA).2.2.2 g (mem_sInter.mp hx A hA)
      · intro A hA
        exact sInter_subset_of_mem hA
    · exact ⟨Y,⟨Subset.rfl,hne,hY,hI⟩,fun A hA => False.elim (hneC ⟨A,hA⟩)⟩)
  obtain ⟨hBY,hBne,hBc,hBI⟩ := hB.prop
  refine ⟨B,hBY,hBc,hBne,hBI,?_⟩
  intro x hx
  have hs := orbitClosure_subset_of_invariant hBI hBc hx
  have hmem : closure (MulAction.orbit H x) ∈ S :=
    ⟨hs.trans hBY,⟨x,subset_closure (MulAction.mem_orbit_self x)⟩,
      isClosed_closure,(orbit_invariant x).closure⟩
  exact hB.eq_of_le hmem hs

theorem MinimalAction.eq_of_mem {H X : Type*} [Group H] [MulAction H X]
    [TopologicalSpace X] {A B : Set X} (hA : MinimalAction H A) (hB : MinimalAction H B)
    {x : X} (hx : x ∈ A) (hx' : x ∈ B) : A = B := by
  rw [← hA.dense x hx,← hB.dense x hx']

theorem MinimalAction.orbit_meets_open {H X : Type*} [Group H] [MulAction H X]
    [TopologicalSpace X] {Y U : Set X} (hY : MinimalAction H Y) (hU : IsOpen U)
    {x y : X} (hx : x ∈ Y) (hy : y ∈ Y) (hyU : y ∈ U) :
    ∃ g : H, g • x ∈ U := by
  have hy' : y ∈ closure (MulAction.orbit H x) := by rw [hY.dense x hx]; exact hy
  obtain ⟨z,hz,⟨g,rfl⟩⟩ := mem_closure_iff.mp hy' U hU hyU
  exact ⟨g,hz⟩

/-- An infinite compact minimal set has no isolated points even relative to
the ambient topology. Use compactness of the cover by translates of U. -/
theorem MinimalAction.exists_ne_in_open {H X : Type*} [Group H] [MulAction H X]
    [TopologicalSpace X] [ContinuousConstSMul H X] {Y U : Set X}
    (hY : MinimalAction H Y) (hYC : IsCompact Y) (hInf : Y.Infinite)
    {x : X} (hx : x ∈ Y) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ y ∈ Y, y ∈ U ∧ y ≠ x := by
  classical
  by_contra! h
  let O (g : H) := (g • ·) ⁻¹' U
  have hcover : Y ⊆ ⋃ g, O g := by
    intro y hy
    obtain ⟨g,hg⟩ := hY.orbit_meets_open hU hy hx hxU
    exact mem_iUnion.mpr ⟨g,hg⟩
  obtain ⟨s,hs⟩ := hYC.elim_finite_subcover O
    (fun g => hU.preimage (continuous_const_smul g)) hcover
  have hfin : Y.Finite := (s.finite_toSet.image fun g : H => g⁻¹ • x).subset (by
    intro y hy
    obtain ⟨g,hg,hgy⟩ := mem_iUnion₂.mp (hs hy)
    have he := h (g • y) (hY.invariant g hy) hgy
    exact ⟨g,hg,by change g⁻¹ • x = y; rw [← he,inv_smul_smul]⟩)
  exact hInf hfin

/-- Continuous equivariant projection of a minimal compact action. -/
theorem MinimalAction.image {H X Z : Type*} [Group H] [MulAction H X] [MulAction H Z]
    [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z]
    {B : Set X} (hB : MinimalAction H B) (hBC : IsCompact B)
    {f : X → Z} (hf : Continuous f) (heq : ∀ (g : H) (x : X), f (g • x) = g • f x) :
    MinimalAction H (f '' B) := by
  have hI : InvariantSet H (f '' B) := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨g • x,hB.invariant g hx,heq g x⟩
  have hC := (hBC.image hf).isClosed
  refine ⟨hC,hB.nonempty.image _,hI,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply Subset.antisymm (orbitClosure_subset_of_invariant hI hC ⟨x,hx,rfl⟩)
  have hm : MapsTo f (MulAction.orbit H x) (MulAction.orbit H (f x)) := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g,(heq g x).symm⟩
  rintro _ ⟨y,hy,rfl⟩
  apply hm.closure hf
  rwa [hB.dense x hx]

/-- Lemma 8.1. The constructed element has no positive period at x, and
every positive iterate stays in the desired punctured ambient neighborhood. -/
theorem trapping_return {D : Subgroup V} {Y U : Set Cantor} (hY : MinimalAction D Y)
    (hInf : Y.Infinite) {a : D} (ha : Pure (a : V))
    (hNF : Disjoint Y (identityLocus (a : V))) {x : Cantor}
    (hx : x ∈ Y) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ g : D, ¬ IsOfFinOrder g ∧ ∀ m : ℕ, 0 < m →
      (g : V)^m • x ∈ U ∧ (g : V)^m • x ≠ x := by
  obtain ⟨hq,_hr⟩ := ha.both_signs hY.closed hInf (hY.invariant a) (hY.invariant a⁻¹) hNF
  obtain ⟨q,hqY,hqs⟩ := hq
  let O := pointBasin (a : V) q
  have hO : IsOpen O := isOpen_pointBasin hqs
  obtain ⟨b,hb⟩ := hY.orbit_meets_open hO hx hqY (mem_pointBasin_self hqs)
  let W := U ∩ ((b : V) • ·) ⁻¹' O
  have hW : IsOpen W := hU.inter (hO.preimage (continuous_action b))
  have hxW : x ∈ W := ⟨hxU,hb⟩
  obtain ⟨y,hy,hym,hyne⟩ := hY.exists_ne_in_open hY.closed.isCompact hInf hx hW hxW
  have hWo : IsOpen (W \ {x}) := hW.sdiff isClosed_singleton
  obtain ⟨t,ht⟩ := hY.orbit_meets_open hWo hqY hy ⟨hym,hyne⟩
  obtain ⟨B,⟨z,k,rfl⟩,hmem,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open ht hWo
  let C := PiNat.wordCylinder (initialWord z k)
  have hC : IsOpen C := PiNat.isOpen_wordCylinder _
  have hCC : IsCompact C := (PiNat.isClosed_wordCylinder _).isCompact
  change (t : V) • q ∈ PiNat.cylinder z k at hmem
  have htC : (t : V) • q ∈ C := by simpa [C,initialWord,PiNat.wordCylinder_reverse_res] using hmem
  have hCW : C ⊆ W \ {x} := by simpa [C,initialWord,PiNat.wordCylinder_reverse_res] using hsub
  let Q := ((b : V) • ·) '' C ∪ {(b : V) • x}
  have hQC : IsCompact Q := (hCC.image (continuous_action b)).union isCompact_singleton
  have hQO : Q ⊆ O := by
    rintro _ (⟨z,hz,rfl⟩ | he)
    · exact (hCW hz).1.2
    · rw [mem_singleton_iff.mp he]
      exact hb
  obtain ⟨n,hn⟩ := (pointBasin_uniform hqs hQC hQO
    (hC.preimage (continuous_action t)) htC 0 (by norm_num : (0 : ℝ) < 1)).exists
  let g : D := t*a^n*b
  have hmap : MapsTo ((g : V) • ·) C C := by
    intro z hz
    change ((t : V) * (a : V)^n * (b : V)) • z ∈ C
    rw [mul_smul,mul_smul]
    exact hn.1 (Or.inl ⟨z,hz,rfl⟩)
  have hfirst : (g : V) • x ∈ C := by
    change ((t : V) * (a : V)^n * (b : V)) • x ∈ C
    rw [mul_smul,mul_smul]
    exact hn.1 (Or.inr rfl)
  have hiter (m : ℕ) (hm : 0 < m) : (g : V)^m • x ∈ C := by
    have hh := mapsTo_pow hmap (m-1) hfirst
    change (g : V)^(m-1) • ((g : V) • x) ∈ C at hh
    rwa [← mul_smul,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ m)] at hh
  have hout (m : ℕ) (hm : 0 < m) : (g : V)^m • x ≠ x := by
    intro he
    exact (hCW (hiter m hm)).2 (by rw [he]; rfl)
  refine ⟨g,?_,fun m hm => ⟨(hCW (hiter m hm)).1.1,hout m hm⟩⟩
  intro hg
  obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  exact hout m hm (by rw [← Subgroup.coe_pow,he,Subgroup.coe_one,one_smul])

end Trichotomy
