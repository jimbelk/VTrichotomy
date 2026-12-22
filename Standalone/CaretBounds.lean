import EndpointKernels
import QuantitativeDisplacement
import PaperLib.GroupTheory.Thompson.ArityReduction

namespace Trichotomy
open Set PaperLib
open scoped Pointwise BigOperators

/-- Minimum number of carets, transported from the verified reduced-pair
theory on the binary branching alphabet Bool. -/
noncomputable def caretCount (g : V) : ℕ :=
  ThompsonGroupVn.numCarets (ThompsonGroupVn.boolMulEquiv.symm g)

@[simp] theorem caretCount_one : caretCount 1 = 0 := by simp [caretCount]
@[simp] theorem caretCount_inv (g : V) : caretCount g⁻¹ = caretCount g := by simp [caretCount]
theorem caretCount_mul_le (g h : V) : caretCount (g*h) ≤ caretCount g+caretCount h := by
  simp only [caretCount,map_mul]
  exact ThompsonGroupVn.numCarets_mul_le _ _

noncomputable def minDomain (g : V) : ArityTree Bool :=
  (ThompsonGroupVn.exists_reducedTreePair (ThompsonGroupVn.boolMulEquiv.symm g)).choose

theorem minDomain_numInternal (g : V) : (minDomain g).numInternal = caretCount g := rfl

theorem minDomain_table (g : V) : ∃ R : ArityTree Bool,
    ∃ σ : Fin (minDomain g).numLeaves ≃ Fin R.numLeaves,
      ThompsonGroupVn.boolMulEquiv (ThompsonGroupVn.mkTreePair (minDomain g) R σ) = g := by
  obtain ⟨R,σ,_,he⟩ :=
    (ThompsonGroupVn.exists_reducedTreePair (ThompsonGroupVn.boolMulEquiv.symm g)).choose_spec
  exact ⟨R,σ,by unfold minDomain; rw [he,MulEquiv.apply_symm_apply]⟩

/-- The neutral locus is constant on every leaf cylinder of a minimal table. -/
theorem minDomain_identity_constant (g : V) (i : Fin (minDomain g).numLeaves)
    {x y : Cantor} (hx : x ∈ PiNat.wordCylinder ((minDomain g).leafAddr i))
    (hy : y ∈ PiNat.wordCylinder ((minDomain g).leafAddr i)) :
    x ∈ identityLocus g ↔ y ∈ identityLocus g := by
  obtain ⟨R,σ,hg⟩ := minDomain_table g
  let D := minDomain g
  let D' := ArityTree.boolEquivBinaryTree D
  let R' := ArityTree.boolEquivBinaryTree R
  let i' := i.cast (ArityTree.numLeaves_boolEquivBinaryTree D).symm
  let τ := (finCongr (ArityTree.numLeaves_boolEquivBinaryTree D)).trans
    (σ.trans (finCongr (ArityTree.numLeaves_boolEquivBinaryTree R).symm))
  have hg' : ThompsonGroupV.mkTreePair D' R' τ = g := by
    simpa only [ThompsonGroupVn.boolMulEquiv_mkTreePair] using hg
  have he : D'.leafAddr i' = D.leafAddr i := ArityTree.leafAddr_boolEquivBinaryTree D i
  have hx' : x ∈ PiNat.wordCylinder (D'.leafAddr i') := by rwa [he]
  have hy' : y ∈ PiNat.wordCylinder (D'.leafAddr i') := by rwa [he]
  by_cases hh : R'.leafAddr (τ i') = D'.leafAddr i'
  · have hb := ThompsonGroupV.mkTreePair_smul_prependWord D' R' τ i'
    change Branch (ThompsonGroupV.mkTreePair D' R' τ) _ _ at hb
    rw [hg',hh] at hb
    exact iff_of_true (hb.mem_identityLocus hx') (hb.mem_identityLocus hy')
  · have hn : ∀ z ∈ PiNat.wordCylinder (D'.leafAddr i'), z ∉ identityLocus g := by
      intro z hz hI
      rw [← hg',identityLocus,ThompsonGroupV.clopenSupport_mkTreePair] at hI
      exact hI (mem_biUnion hh hz)
    exact iff_of_false (hn x hx') (hn y hy')

/-- Common refinement with internal vertex count bounded by the sum of those
of the individual trees. This is the finite-family version of Jim's supTree. -/
theorem exists_common_refinement {I : Type*} (F : Finset I) (D : I → ArityTree Bool) :
    ∃ M : ArityTree Bool, M.numInternal ≤ ∑ i ∈ F, (D i).numInternal ∧
      ∀ i ∈ F, (D i).IsRefinement M := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨.leaf,by simp,by simp⟩
  | @insert i F hi ih =>
    obtain ⟨M,hM,hR⟩ := ih
    refine ⟨(D i).supTree M,?_,?_⟩
    · rw [Finset.sum_insert hi]
      exact (ArityTree.numInternal_supTree_le _ _).trans (Nat.add_le_add_left hM _)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ArityTree.isRefinement_supTree_left _ _
      · exact (hR j hj).trans (ArityTree.isRefinement_supTree_right _ _)

theorem binary_numLeaves (M : ArityTree Bool) : M.numLeaves = M.numInternal+1 := by
  have h := M.numLeaves_add_numInternal
  simp at h
  omega

/-- On each leaf cylinder of the common refinement, every candidate's
ambient identity-germ predicate is constant. -/
theorem exists_membership_atoms {I : Type*} [Fintype I] (g : I → V) :
    ∃ M : ArityTree Bool, M.numLeaves ≤ 1 + ∑ i : I, caretCount (g i) ∧
      ∀ (j : Fin M.numLeaves) (i : I) (x y : Cantor),
        x ∈ PiNat.wordCylinder (M.leafAddr j) → y ∈ PiNat.wordCylinder (M.leafAddr j) →
        (x ∈ identityLocus (g i) ↔ y ∈ identityLocus (g i)) := by
  classical
  obtain ⟨M,hM,hR⟩ := exists_common_refinement Finset.univ (fun i => minDomain (g i))
  refine ⟨M,?_,?_⟩
  · rw [binary_numLeaves]
    simp only [minDomain_numInternal] at hM
    omega
  · intro j i x y hx hy
    obtain ⟨u,hu,hpre⟩ := hR i (Finset.mem_univ _) _ (M.leafAddr_mem_leaves j)
    obtain ⟨l,rfl⟩ := ArityTree.mem_leaves_iff_exists_leafAddr.mp hu
    exact minDomain_identity_constant _ l (hpre.wordCylinder_subset hx) (hpre.wordCylinder_subset hy)

/-- Subadditivity on words in an arbitrary generating family. -/
theorem caretCount_le_wordLength {G : Subgroup V} {I : Type*}
    (P : Group.Generators G I) {C : ℕ} (hC : ∀ i, caretCount (P.val i : V) ≤ C)
    (g : G) : caretCount (g : V) ≤ C * P.wordLength g := by
  obtain ⟨l,hl,rfl⟩ := P.exists_isGeodesic g
  rw [hl.eq]
  clear hl
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨i,b⟩
    rw [P.wordProd_cons,List.length_cons]
    have hgen : caretCount ((cond b (P.val i) (P.val i)⁻¹ : G) : V) ≤ C := by
      cases b <;> simpa using hC i
    have hh := caretCount_mul_le ((cond b (P.val i) (P.val i)⁻¹ : G) : V) (P.wordProd l : V)
    change caretCount (((cond b (P.val i) (P.val i)⁻¹ : G) : V) * (P.wordProd l : V)) ≤ _
    rw [Nat.mul_succ]
    omega

end Trichotomy
