import EndpointBasins

namespace Trichotomy
open Set Filter
open scoped Pointwise Topology

/-- A self-map which strictly contracts on each piece of a disjoint cyclic
family has at most one fixed point of a specified positive power per piece. -/
theorem periodic_unique_on_piece {ι : Type*} {k : V} (U : ι → Set Cantor) (α : ι → ι)
    (hmap : ∀ i, MapsTo (k • ·) (U i) (U (α i)))
    (hcon : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, x ≠ y →
      cantorDist (k • x) (k • y) < cantorDist x y)
    {m : ℕ} (hm : 0 < m) {i : ι} {x y : Cantor}
    (hx : x ∈ U i) (hy : y ∈ U i) (hfx : k^m • x = x) (hfy : k^m • y = y) :
    x = y := by
  by_contra hne
  have hstep (n : ℕ) : ∃ j, k^n • x ∈ U j ∧ k^n • y ∈ U j := by
    induction n with
    | zero => exact ⟨i,by simpa,by simpa⟩
    | succ n ih =>
      obtain ⟨j,hj,hj'⟩ := ih
      exact ⟨α j,by rw [pow_succ',mul_smul]; exact hmap j hj,
        by rw [pow_succ',mul_smul]; exact hmap j hj'⟩
  have hlt (n : ℕ) : cantorDist (k^(n+1) • x) (k^(n+1) • y) <
      cantorDist (k^n • x) (k^n • y) := by
    obtain ⟨j,hj,hj'⟩ := hstep n
    rw [pow_succ',mul_smul,mul_smul]
    exact hcon j _ hj _ hj' (fun he => hne (by simpa only [inv_smul_smul] using congrArg (fun z : Cantor => (k^n)⁻¹ • z) he))
  have hd : StrictAnti (fun n : ℕ => cantorDist (k^n • x) (k^n • y)) :=
    strictAnti_nat_of_succ_lt hlt
  have hh := hd hm
  simp only [pow_zero,one_smul,hfx,hfy] at hh
  exact (lt_irrefl _) hh

/-- Counting periodic points by the image of the transition map; the use of
a positive return ensures the occupied vertex lies in that image. -/
theorem periodic_card_le_range {ι : Type*} [Finite ι] {k : V}
    (U : ι → Set Cantor) (α : ι → ι)
    (hmap : ∀ i, MapsTo (k • ·) (U i) (U (α i)))
    (hcon : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, x ≠ y →
      cantorDist (k • x) (k • y) < cantorDist x y)
    {P : Set Cantor} {m : ℕ} (hm : 0 < m)
    (hP : P ⊆ ⋃ i, U i) (hfix : ∀ x ∈ P, k^m • x = x) :
    P.Finite ∧ Nat.card P ≤ Nat.card (Set.range α) := by
  classical
  have hInv : MapsTo (k • ·) (⋃ i, U i) (⋃ i, U i) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨α i,hmap i hi⟩
  have hex (p : P) : ∃ j : Set.range α, (p : Cantor) ∈ U j.val := by
    have hh := mapsTo_pow hInv (m-1) (hP p.property)
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    refine ⟨⟨α i,⟨i,rfl⟩⟩,?_⟩
    have he := hmap i hi
    change k • (k^(m-1) • (p : Cantor)) ∈ U (α i) at he
    rw [← mul_smul,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m),hfix _ p.property] at he
    exact he
  choose j hj using hex
  have hinj : Function.Injective j := by
    intro p q he
    apply Subtype.ext
    apply periodic_unique_on_piece U α hmap hcon hm (hj p) (hfx := hfix _ p.property)
      (hfy := hfix _ q.property)
    rw [he]
    exact hj q
  have hf : Finite P := Finite.of_injective j hinj
  exact ⟨Set.toFinite P,Nat.card_le_card_of_injective j hinj⟩

theorem union_mapsTo {ι : Type*} {k : V} (U : ι → Set Cantor) (α : ι → ι)
    (hmap : ∀ i, MapsTo (k • ·) (U i) (U (α i))) :
    MapsTo (k • ·) (⋃ i, U i) (⋃ i, U i) := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨α i,hmap i hi⟩

theorem union_positive {ι : Type*} {k : V} (U : ι → Set Cantor)
    (hpos : ∀ i, ∀ x ∈ U i, 0 < displacement k x) :
    ∀ x ∈ ⋃ i, U i, 0 < displacement k x := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact hpos i x hi

/-- The counting argument for the two trapping families in Lemma 7.1.
The contractions and displacement inequalities are on the ambient sets. -/
theorem signed_periodic_count {ι κ : Type*} [Finite ι] [Finite κ]
    {k : V} {X : Set Cantor} (U : ι → Set Cantor) (W : κ → Set Cantor)
    (α : ι → ι) (β : κ → κ)
    (_hdis : Disjoint (⋃ i, U i) (⋃ j, W j))
    (hU : ∀ i, MapsTo (k • ·) (U i) (U (α i)))
    (hW : ∀ j, MapsTo (k⁻¹ • ·) (W j) (W (β j)))
    (hentr : MapsTo (k • ·) (X \ ⋃ j, W j) (⋃ i, U i))
    (hposU : ∀ i, ∀ x ∈ U i, 0 < displacement k x)
    (hposW : ∀ j, ∀ x ∈ W j, 0 < displacement k⁻¹ x)
    (hconU : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, x ≠ y →
      cantorDist (k • x) (k • y) < cantorDist x y)
    (hconW : ∀ j, ∀ x ∈ W j, ∀ y ∈ W j, x ≠ y →
      cantorDist (k⁻¹ • x) (k⁻¹ • y) < cantorDist x y)
    {m : ℕ} (hm : 0 < m) :
    Disjoint X (identityLocus (k^m)) ∧
      Nat.card (X ∩ sinks (k^m) : Set Cantor) ≤ Nat.card (Set.range α) ∧
      Nat.card (X ∩ sources (k^m) : Set Cantor) ≤ Nat.card (Set.range β) := by
  let A := ⋃ i, U i
  let R := ⋃ j, W j
  have hAI := union_mapsTo U α hU
  have hRI := union_mapsTo W β hW
  have hAp := union_positive U hposU
  have hRp := union_positive W hposW
  have hloc {x : Cantor} (hx : x ∈ X) (hfx : k^m • x = x) : x ∈ A ∨ x ∈ R := by
    by_cases hr : x ∈ R
    · exact Or.inr hr
    · left
      have hh := mapsTo_pow hAI (m-1) (hentr (show x ∈ X \ R from ⟨hx,hr⟩))
      change k^(m-1) • (k • x) ∈ A at hh
      rwa [← mul_smul,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ m),hfx] at hh
  have hap {x : Cantor} (hx : x ∈ A) : 0 < displacement (k^m) x :=
    displacement_pow_pos hAI hAp hm hx
  have hrp {x : Cantor} (hx : x ∈ R) (hf : k^m • x = x) : displacement (k^m) x < 0 := by
    have hp := displacement_pow_pos hRI hRp hm hx
    rw [inv_pow,displacement_inv_of_fixed hf] at hp
    omega
  refine ⟨Set.disjoint_left.mpr ?_,?_,?_⟩
  · intro x hx hi
    have hf := smul_eq_of_mem_identityLocus hi
    have hz := displacement_eq_zero_of_mem_identityLocus hi
    rcases hloc hx hf with ha | hr
    · exact (hap ha).ne' hz
    · exact (hrp hr hf).ne hz
  · apply (periodic_card_le_range U α hU hconU (P := X ∩ sinks (k^m)) hm ?_ (fun x hx => hx.2.1)).2
    intro x hx
    rcases hloc hx.1 hx.2.1 with ha | hr
    · exact ha
    · exact False.elim ((not_lt_of_ge hx.2.2.le) (hrp hr hx.2.1))
  · apply (periodic_card_le_range W β hW hconW (P := X ∩ sources (k^m)) hm ?_ ?_).2
    · intro x hx
      rcases hloc hx.1 hx.2.1 with ha | hr
      · exact False.elim ((not_lt_of_ge (hap ha).le) hx.2.2)
      · exact hr
    · intro x hx
      rw [inv_pow]
      exact inv_fixed hx.2.1

end Trichotomy
