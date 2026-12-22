import AlgebraicObstructions

namespace Trichotomy

/-- A finite-index virtually cyclic subgroup makes the whole group virtually
cyclic. This is the upward implication used for a finite deletion orbit. -/
theorem virtuallyCyclic_of_finiteIndex {H : Type*} [Group H] (P : Subgroup H)
    [P.FiniteIndex] (hP : Group.IsVirtuallyCyclic P) : Group.IsVirtuallyCyclic H := by
  obtain ⟨Q,hQ,hQi⟩ := hP.exists_isCyclic_and_finiteIndex
  let R := Q.map P.subtype
  let _ : IsCyclic Q := hQ
  have hc : IsCyclic R := isCyclic_of_surjective _ (P.subtype.subgroupMap_surjective Q)
  have hRP : R ≤ P := by
    rintro x ⟨y,hy,rfl⟩
    exact y.property
  have he : R.subgroupOf P = Q := Subgroup.comap_map_eq_self_of_injective P.subtype_injective Q
  have hi : R.index = Q.index * P.index := by
    rw [← Subgroup.relIndex_mul_index hRP]
    change (R.subgroupOf P).index * P.index = _
    rw [he]
  have hR : R.FiniteIndex := ⟨by rw [hi]; exact Nat.mul_ne_zero hQi.index_ne_zero (Subgroup.index_ne_zero (H := P))⟩
  exact ⟨R,hc,hR⟩

/-- If a subgroup has finite index and is torsion-free, every subgroup all of
whose elements have finite order is finite. The proof injects its cosets
into the finite coset space without needing normality. -/
theorem finite_torsion_subgroup_of_finiteIndex {H : Type*} [Group H]
    (P T : Subgroup H) [P.FiniteIndex] [IsMulTorsionFree P]
    (hT : ∀ t : T, IsOfFinOrder t) : Finite T := by
  let f : T → H ⧸ P := fun t => (t.val : H ⧸ P)
  apply Finite.of_injective f
  intro x y he
  have hmem : (x : H)⁻¹*(y : H) ∈ P := QuotientGroup.eq.mp he
  let z : P := ⟨(x : H)⁻¹*(y : H),hmem⟩
  have hfin : IsOfFinOrder z :=
    P.subtype_injective.isOfFinOrder_iff.mp
      (T.subtype_injective.isOfFinOrder_iff.mpr (hT (x⁻¹*y)))
  have hz : z = 1 := IsOfFinOrder.eq_one' hfin
  have hz' : (x : H)⁻¹*(y : H) = 1 := congrArg Subtype.val hz
  apply Subtype.ext
  have he' := congrArg (fun a : H => (x : H)*a) hz'
  simpa [mul_assoc] using he'.symm

end Trichotomy
