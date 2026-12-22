import PureLimits

/-! # Final interfaces for Lemmas 2.1 and 2.2 -/
namespace Trichotomy
open Set Filter Topology
open scoped Pointwise

/-- Periodicity as a property of a point is unchanged by a positive power. -/
theorem periodic_pow_iff (g : V) (x : Cantor) {n : ℕ} (hn : 0 < n) :
    (∃ p : ℕ, 0 < p ∧ (g^n)^p • x = x) ↔ ∃ p : ℕ, 0 < p ∧ g^p • x = x := by
  constructor
  · rintro ⟨p,hp,hf⟩
    exact ⟨n*p,Nat.mul_pos hn hp,by simpa only [pow_mul] using hf⟩
  · rintro ⟨p,hp,hf⟩
    refine ⟨p,hp,?_⟩
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_smul_of_fixed hf n

theorem Pure.conj {g : V} (h : Pure g) (a : V) : Pure (a*g*a⁻¹) := by
  intro x n hn hf
  have he : (a*g*a⁻¹)^n = a*g^n*a⁻¹ := by
    clear hn hf
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,ih]
      group
  rw [he,mul_smul,mul_smul] at hf
  have hfixn : g^n • (a⁻¹ • x) = a⁻¹ • x := by
    apply MulAction.injective a
    change a • (g^n • (a⁻¹ • x)) = a • (a⁻¹ • x)
    rwa [smul_inv_smul]
  rw [mul_smul,mul_smul,h (a⁻¹ • x) n hn hfixn,smul_inv_smul]

theorem cantorDist_pos_of_ne {x y : Cantor} (h : x ≠ y) : 0 < cantorDist x y := by
  unfold cantorDist
  rw [PiNat.dist_eq_of_ne h]
  positivity

/-- A nonempty set of distance quotients with 0 adjoined, to handle singleton and empty Q. -/
def lipRatios (g : V) (Q : Set Cantor) : Set ℝ :=
  {0} ∪ {r | ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧
    r = cantorDist (g • x) (g • y) / cantorDist x y}

noncomputable def lipOn (g : V) (Q : Set Cantor) : ℝ := sSup (lipRatios g Q)

theorem lipRatios_nonempty (g : V) (Q : Set Cantor) : (lipRatios g Q).Nonempty :=
  ⟨0,Or.inl rfl⟩

theorem lipRatios_bddAbove (g : V) (Q : Set Cantor) : BddAbove (lipRatios g Q) := by
  obtain ⟨K,hK,hg⟩ := exists_biLipschitz_bound g
  refine ⟨K,?_⟩
  intro r hr
  rcases hr with h | ⟨x,hx,y,hy,hne,rfl⟩
  · have : r = 0 := h
    linarith
  · exact (div_le_iff₀ (cantorDist_pos_of_ne hne)).mpr (hg x y).2

theorem lipOn_nonneg (g : V) (Q : Set Cantor) : 0 ≤ lipOn g Q :=
  le_csSup (lipRatios_bddAbove g Q) (Or.inl rfl)

theorem lipOn_bound (g : V) (Q : Set Cantor) : LipBound g Q (lipOn g Q) := by
  intro x hx y hy
  by_cases he : x = y
  · subst y
    simp [cantorDist,PiNat.dist_self]
  · have hm : cantorDist (g • x) (g • y) / cantorDist x y ∈ lipRatios g Q :=
      Or.inr ⟨x,hx,y,hy,he,rfl⟩
    exact (div_le_iff₀ (cantorDist_pos_of_ne he)).mp (le_csSup (lipRatios_bddAbove g Q) hm)

theorem lipOn_le_of_bound {g : V} {Q : Set Cantor} {K : ℝ}
    (hK : 0 ≤ K) (h : LipBound g Q K) : lipOn g Q ≤ K := by
  apply csSup_le (lipRatios_nonempty g Q)
  intro r hr
  rcases hr with he | ⟨x,hx,y,hy,hne,rfl⟩
  · have : r = 0 := he
    simpa only [this] using hK
  · exact (div_le_iff₀ (cantorDist_pos_of_ne hne)).mpr (h x hx y hy)

theorem lipOn_eq_zero_of_subsingleton {g : V} {Q : Set Cantor} (h : Q.Subsingleton) :
    lipOn g Q = 0 := by
  apply le_antisymm _ (lipOn_nonneg _ _)
  apply lipOn_le_of_bound le_rfl
  intro x hx y hy
  rw [h hx hy]
  simp [cantorDist,PiNat.dist_self]

/-- Lemma 2.2 in the manuscript's supremum definition of the one-sided Lipschitz constant. -/
theorem Branch.uniform_lipOn_contraction {g : V} {u v : Word}
    (h : Branch g u (u ++ v)) (hv : v ≠ [])
    {Q : Set Cantor} (hQ : IsCompact Q) (hsub : Q ⊆ basin g (PiNat.wordCylinder u)) :
    ∃ (ρ : ℝ) (N : ℕ), 0 < ρ ∧ ρ < 1 ∧
      (∀ x ∈ Q, g^N • x ∈ PiNat.wordCylinder u) ∧
      ∀ n ≥ N, lipOn (g^n) Q ≤ ρ^(n-N) * lipOn (g^N) Q := by
  obtain ⟨N,hN,hc⟩ := h.uniform_contraction hQ hsub
  refine ⟨(1/2 : ℝ)^v.length,N,by positivity,?_,hN,?_⟩
  · exact pow_lt_one₀ (by norm_num) (by norm_num) (List.length_pos_iff.mpr hv).ne'
  · intro n hn
    apply lipOn_le_of_bound
    · exact mul_nonneg (by positivity) (lipOn_nonneg _ _)
    · exact hc n hn _ (lipOn_bound _ _)

/-- A union of trapping branches is open and forward invariant. -/
theorem trapping_union {g : V} {ι : Type*} (u v : ι → Word)
    (h : ∀ i, Branch g (u i) (u i ++ v i)) :
    IsOpen (⋃ i, PiNat.wordCylinder (u i)) ∧
      MapsTo (fun x => g • x) (⋃ i, PiNat.wordCylinder (u i)) (⋃ i, PiNat.wordCylinder (u i)) := by
  refine ⟨isOpen_iUnion (fun i => PiNat.isOpen_wordCylinder (u i)),?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i,(h i).extension_mapsTo hi⟩

/-- The compact-uniform conclusion in the literal union-of-traps formulation. -/
theorem Pure.uniform_entrance_traps {g : V} (h : Pure g) {Q : Set Cantor}
    {ι : Type*} (u v : ι → Word) (hbr : ∀ i, Branch g (u i) (u i ++ v i))
    (hQ : IsCompact Q) (hactive : Q ⊆ (identityLocus g)ᶜ)
    (hnoSources : Disjoint Q (sources g)) (hS : sinks g ⊆ ⋃ i, PiNat.wordCylinder (u i)) :
    ∃ N : ℕ, ∀ x ∈ Q, g^N • x ∈ ⋃ i, PiNat.wordCylinder (u i) := by
  obtain ⟨hO,hI⟩ := trapping_union u v hbr
  exact h.uniform_entrance hQ hactive hnoSources hO hI hS

theorem activeRegion_mapsTo (g : V) :
    MapsTo (fun x => g • x) (identityLocus g)ᶜ (identityLocus g)ᶜ := by
  intro x hx
  change g • x ∉ identityLocus g
  intro hh
  have hfix : g • (g • x) = g • x := smul_eq_of_mem_identityLocus hh
  have he : g • x = x := (MulAction.injective g) hfix
  rw [he] at hh
  exact hx hh

theorem cantor_wordCylinder_infinite (w : Word) : (PiNat.wordCylinder w).Infinite := by
  let f : ℕ → Cantor := fun i j => decide (i = j)
  have hf : Function.Injective f := by
    intro i j h
    have hh := congrFun h i
    simpa [f,eq_comm] using hh
  have h := Set.infinite_range_of_injective ((PiNat.prependWord_injective w).comp hf)
  apply h.mono
  rintro _ ⟨i,rfl⟩
  exact PiNat.prependWord_mem_wordCylinder _ _

theorem activeRegion_infinite {g : V} (hg : g ≠ 1) : ((identityLocus g)ᶜ).Infinite := by
  have he : ThompsonGroupV.clopenSupport g ≠ ∅ :=
    fun h => hg (ThompsonGroupV.clopenSupport_eq_empty_iff.mp h)
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr he
  obtain ⟨B,⟨y,k,rfl⟩,_,hB⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hx
      (ThompsonGroupV.isOpen_clopenSupport g)
  apply (cantor_wordCylinder_infinite (initialWord y k)).mono
  simpa only [initialWord,PiNat.wordCylinder_reverse_res,identityLocus,compl_compl] using hB

/-- Every nonidentity pure element has both a sink and a source. -/
theorem Pure.both_signs_of_ne_one {g : V} (h : Pure g) (hg : g ≠ 1) :
    (sinks g).Nonempty ∧ (sources g).Nonempty := by
  have hinv := activeRegion_mapsTo g⁻¹
  rw [identityLocus_inv] at hinv
  obtain ⟨⟨a,_,ha⟩,⟨b,_,hb⟩⟩ :=
    h.both_signs (isClopen_identityLocus g).isOpen.isClosed_compl
      (activeRegion_infinite hg) (activeRegion_mapsTo g) hinv disjoint_compl_left
  exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩

end Trichotomy
