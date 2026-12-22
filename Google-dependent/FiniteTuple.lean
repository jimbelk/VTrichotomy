import CommutingReturns

namespace Trichotomy
open Set Filter
open scoped Pointwise Topology

/-- For a signed-endpoint tuple in the original orbit closure, every deletion
orbit closure is minimal and has a pure neutral-free element in its deletion
subgroup. The deletion subgroup is recomputed for the new tuple. -/
theorem ShortestTuple.deletion_minimal_and_neutralFree {G : Subgroup V} {M : Set Cantor}
    {r : ℕ} {T S : Fin r → Cantor} (hT : ShortestTuple G M T) (hr : 1 < r)
    (hG : G.FG) (hZ : NoZ2 G) (hM : IsClosed M) (hMI : InvariantSet G M)
    (hS : S ∈ closure (tupleOrbit G T)) {c : G}
    (hc : MinEndpoints G (tupleCoordinateSet G T) c)
    (hA : ∀ k, S k ∈ activeFixed (c : V)) (i : Fin r) :
    let D := deletion G S i
    let Y := closure (MulAction.orbit D (S i))
    MinimalAction D Y ∧ Y.Infinite ∧
      ∃ a : D, Pure (a : V) ∧ Disjoint Y (identityLocus (a : V)) := by
  classical
  dsimp only
  let X := tupleCoordinateSet G T
  let D := deletion G S i
  let Y := closure (MulAction.orbit D (S i))
  have hTS := hT.of_mem_orbitClosure hM hMI hS
  have hfix (k : Fin r) : (c : V) • S k = S k := (hA k).1
  have hdisp (k : Fin r) : displacement (c : V) (S k) ≠ 0 := by
    intro hz
    exact (hA k).2 ((mem_identityLocus_iff_fixed_and_zero _ _).mpr ⟨hfix k,hz⟩)
  have hex : ∃ j : Fin r, j ≠ i := by
    by_contra! h
    have hh := (h ⟨0,by omega⟩).trans (h ⟨1,hr⟩).symm
    have he := congrArg Fin.val hh
    change (0 : ℕ) = 1 at he
    omega
  obtain ⟨j,hji⟩ := hex
  have hInfY : ∀ z ∈ Y, (MulAction.orbit D z).Infinite := fun z hz =>
    deletion_orbits_infinite hZ hTS.finite_kernel (hTS.deletion_infinite hr i) c.property
      hfix hji (hdisp j) hz
  have hSY : S i ∈ Y := subset_closure (MulAction.mem_orbit_self (S i))
  have hYinf : Y.Infinite := (hInfY _ hSY).mono subset_closure
  have hYX : Y ⊆ X := deletionOrbitClosure_subset_coordinateSet hS i
  have hYI : InvariantSet D Y := (orbit_invariant (S i)).closure
  have hCY : MapsTo ((c : V) • ·) Y Y :=
    deletion_orbitClosure_normalizer i c.property hfix
  have hCY' : MapsTo ((c : V)⁻¹ • ·) Y Y :=
    deletion_orbitClosure_normalizer i (G.inv_mem c.property) (fun k => inv_fixed (hfix k))
  have hn : ∀ d ∈ D, (c : V)*d*(c : V)⁻¹ ∈ D :=
    fun d hd => deletion_conj_mem c.property hfix hd
  have hn' : ∀ d ∈ D, (c : V)⁻¹*d*(c : V) ∈ D :=
    fun d hd => deletion_conj_mem_inv c.property hfix hd
  have hX := tupleCoordinateSet_closed (G := G) T
  have hXI := tupleCoordinateSet_invariant (G := G) T
  have hInfX := hT.coordinateSet_infinite_orbits hr hZ hG hM hMI
  obtain ⟨a,ha,hNF,_⟩ := normalized_exists_neutralFree D hc.pure isClosed_closure ⟨S i,hSY⟩
    (fun d hd => hYI ⟨d,hd⟩) hCY hCY' hInfY (hc.neutralFree.mono_left hYX) hn
  refine ⟨?_,hYinf,a,ha,hNF⟩
  have he := hA i
  rw [activeFixed_eq] at he
  rcases he with hs | hs
  · exact minimal_of_sink_orbitClosure (deletion_le G S i) hc hX hXI hInfX isClosed_closure
      hYI hYX hInfY hCY hCY' hn hn' ⟨hSY,hs⟩ rfl
  · exact minimal_of_source_orbitClosure (deletion_le G S i) hc hX hXI hInfX isClosed_closure
      hYI hYX hInfY hCY hCY' hn hn' ⟨hSY,hs⟩ rfl

/-- The two opposite signs and the trapping returns contradict the exclusion
of Z². Thus a shortest nonempty finite-kernel tuple cannot have length > 1. -/
theorem ShortestTuple.length_eq_one {G : Subgroup V} {M : Set Cantor}
    {r : ℕ} {T : Fin r → Cantor} (hT : ShortestTuple G M T)
    (hG : G.FG) (hZ : NoZ2 G) (hM : IsClosed M) (hMI : InvariantSet G M) :
    r = 1 := by
  classical
  by_contra hne
  have hr : 1 < r := by have := hT.positive; omega
  let X := tupleCoordinateSet G T
  have hX := tupleCoordinateSet_closed (G := G) T
  have hXI := tupleCoordinateSet_invariant (G := G) T
  have hInf := hT.coordinateSet_infinite_orbits hr hZ hG hM hMI
  have hXne : X.Nonempty := ⟨T ⟨0,by omega⟩,
    tupleCoordinateSet_mem (subset_closure (mem_tupleOrbit_self G T)) _⟩
  obtain ⟨c,hc⟩ := exists_minEndpoints hG hX hXne hXI hInf
  obtain ⟨S,hS,hA,⟨i,hi⟩,⟨j,hj⟩⟩ := hT.exists_mixed_tuple hr hZ hG hM hMI hc
  have hij : i ≠ j := by
    intro he
    rw [he] at hi
    exact (not_lt_of_ge hi.2.le) hj.2
  obtain ⟨hYi,hYinf,ai,hai,haNF⟩ :=
    hT.deletion_minimal_and_neutralFree hr hG hZ hM hMI hS hc hA i
  obtain ⟨hYj,hYjinf,aj,haj,hajNF⟩ :=
    hT.deletion_minimal_and_neutralFree hr hG hZ hM hMI hS hc hA j
  have hxi : S i ∈ closure (MulAction.orbit (deletion G S i) (S i)) :=
    subset_closure (MulAction.mem_orbit_self (S i))
  have hxj : S j ∈ closure (MulAction.orbit (deletion G S j) (S j)) :=
    subset_closure (MulAction.mem_orbit_self (S j))
  obtain ⟨g,hgo,hgr⟩ := trapping_return hYi hYinf hai haNF hxi
    (isOpen_pointBasin hi) (mem_pointBasin_self hi)
  have hj' : S j ∈ sinks ((c : V)⁻¹) := by rwa [sinks_inv]
  obtain ⟨h,hho,hhr⟩ := trapping_return hYj hYjinf haj hajNF hxj
    (isOpen_pointBasin hj') (mem_pointBasin_self hj')
  have hTS := hT.of_mem_orbitClosure hM hMI hS
  apply hZ
  exact embedsZ2_of_opposite_returns hij
    ((ambientTupleKernel_finite_iff G S).mpr hTS.finite_kernel)
    c.property (fun l => (hA l).1) g.property h.property
    (fun ho => hgo ((deletion G S i).subtype_injective.isOfFinOrder_iff.mp ho))
    (fun ho => hho ((deletion G S j).subtype_injective.isOfFinOrder_iff.mp ho))
    (by simpa only [pow_one] using (hgr 1 Nat.one_pos).1) (fun m hm => (hhr m hm).1)

theorem jointKernel_singleton_eq (G : Subgroup V) (T : Fin 1 → Cantor) :
    jointKernel G T = germKernel G (T 0) := by
  ext g
  rw [mem_jointKernel]
  exact ⟨fun h => h 0,fun h i => by have he : i = 0 := Fin.eq_zero i; rw [he]; exact h⟩

/-- Target A: the dynamical assertion of Theorem 1.3, independently of any
virtually-free bridge or Hume–Mackay theorem. -/
theorem finite_tuple_reduction {G : Subgroup V} (hG : G.FG) (hZ : NoZ2 G)
    {M : Set Cantor} (hM : IsClosed M) (hMI : InvariantSet G M)
    (h : ∃ r : ℕ, 0 < r ∧ ∃ T : Fin r → Cantor,
      (∀ i, T i ∈ M) ∧ Finite (jointKernel G T)) :
    ∃ x ∈ M, Finite (germKernel G x) := by
  obtain ⟨r,T,hT⟩ := exists_shortestTuple h
  have hr := hT.length_eq_one hG hZ hM hMI
  subst r
  refine ⟨T 0,hT.mem 0,?_⟩
  rw [← jointKernel_singleton_eq G T]
  exact hT.finite_kernel

end Trichotomy
