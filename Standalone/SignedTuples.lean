import TupleEndpointReduction

namespace Trichotomy
open Set Filter
open scoped Pointwise Topology

theorem tupleOrbitClosure_mono {G : Subgroup V} {ι : Type*} {T S : ι → Cantor}
    (hS : S ∈ closure (tupleOrbit G T)) :
    closure (tupleOrbit G S) ⊆ closure (tupleOrbit G T) := by
  rw [tupleOrbit_eq_orbit]
  exact orbitClosure_subset_of_invariant (tupleOrbitClosure_invariant G T) isClosed_closure hS

theorem deletionOrbitClosure_subset_coordinateSet {G : Subgroup V} {ι : Type*}
    {T S : ι → Cantor} (hS : S ∈ closure (tupleOrbit G T)) (i : ι) :
    closure (MulAction.orbit (deletion G S i) (S i)) ⊆ tupleCoordinateSet G T := by
  classical
  intro z hz
  have hh := tupleOrbitClosure_mono hS (update_mem_tupleOrbitClosure S i hz)
  simpa only [Function.update_self] using tupleCoordinateSet_mem hh i

/-- Move a finite tuple off the sources, then take a forward limit. -/
theorem exists_sink_tuple {G : Subgroup V} {X : Set Cantor} {c : G}
    (hc : Pure (c : V)) (hNF : Disjoint X (identityLocus (c : V)))
    (hX : IsClosed X) (hI : InvariantSet G X)
    (hinf : ∀ x ∈ X, (MulAction.orbit G x).Infinite)
    {ι : Type*} [Finite ι] {T : ι → Cantor} (hT : ∀ i, T i ∈ X) :
    ∃ S : ι → Cantor, S ∈ closure (tupleOrbit G T) ∧ ∀ i, S i ∈ X ∩ sinks (c : V) := by
  classical
  obtain ⟨t,ht⟩ := finiteSet_displacement_on (H := G) (E := Set.range T)
    (F := sources (c : V)) (by rintro _ ⟨j,rfl⟩; exact hinf _ (hT j))
    (Set.finite_range _) (sources_finite _)
  let W : ι → Cantor := fun i => (t : V) • T i
  have hW : W ∈ closure (tupleOrbit G T) := subset_closure ⟨t,rfl⟩
  have hWX i : W i ∈ X := hI t (hT i)
  have hWr i : W i ∉ sources (c : V) :=
    Set.disjoint_left.mp ht (show t • T i ∈ t • Set.range T from ⟨T i,⟨i,rfl⟩,rfl⟩)
  have hex (i : ι) : ∃ q ∈ X ∩ sinks (c : V),
      Tendsto (fun n : ℕ => (c : V)^n • W i) atTop (𝓝 q) := by
    obtain ⟨q,hq,hlim⟩ := hc.forward_limit (Set.disjoint_left.mp hNF (hWX i)) (hWr i)
    exact ⟨q,⟨hX.mem_of_tendsto hlim (Eventually.of_forall fun n => mapsTo_pow (hI c) n (hWX i)),hq⟩,hlim⟩
  choose S hS hlim using hex
  exact ⟨S,tupleOrbitClosure_mono hW
    (tuple_limit_mem_closure c.property (tendsto_pi_nhds.mpr hlim)),hS⟩

/-- Starting with a shortest tuple of length at least two, construct a tuple
in its orbit closure with entries all endpoints of the minimizing pure
element, and with both signs represented. -/
theorem ShortestTuple.exists_mixed_tuple {G : Subgroup V} {M : Set Cantor}
    {r : ℕ} {T : Fin r → Cantor} (hT : ShortestTuple G M T) (hr : 1 < r)
    (hZ : NoZ2 G) (hG : G.FG) (hM : IsClosed M) (hI : InvariantSet G M)
    {c : G} (hc : MinEndpoints G (tupleCoordinateSet G T) c) :
    ∃ S : Fin r → Cantor, S ∈ closure (tupleOrbit G T) ∧
      (∀ k, S k ∈ activeFixed (c : V)) ∧
      (∃ i, S i ∈ sinks (c : V)) ∧ (∃ j, S j ∈ sources (c : V)) := by
  classical
  let X := tupleCoordinateSet G T
  have hX : IsClosed X := tupleCoordinateSet_closed T
  have hXI : InvariantSet G X := tupleCoordinateSet_invariant T
  have hInf := hT.coordinateSet_infinite_orbits hr hZ hG hM hI
  obtain ⟨S,hS,hSs⟩ := exists_sink_tuple hc.pure hc.neutralFree hX hXI hInf
    (fun i => tupleCoordinateSet_mem (subset_closure (mem_tupleOrbit_self G T)) i)
  have hTS := hT.of_mem_orbitClosure hM hI hS
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,hr⟩
  have hji : j ≠ i := by
    intro he
    have hh := congrArg Fin.val he
    change (1 : ℕ) = 0 at hh
    omega
  have hfix (k : Fin r) : (c : V) • S k = S k := (hSs k).2.1
  let Y := closure (MulAction.orbit (deletion G S i) (S i))
  have hYinf : Y.Infinite := (deletion_orbits_infinite hZ hTS.finite_kernel
    (hTS.deletion_infinite hr i) c.property hfix hji (hSs j).2.2.ne'
    (show S i ∈ Y from subset_closure (MulAction.mem_orbit_self (S i)))).mono subset_closure
  have hYX : Y ⊆ X := deletionOrbitClosure_subset_coordinateSet hS i
  have hYci : MapsTo ((c : V)⁻¹ • ·) Y Y :=
    deletion_orbitClosure_normalizer i (G.inv_mem c.property) (fun k => inv_fixed (hfix k))
  have hex : ∃ z ∈ Y, z ∉ sinks (c : V) := by
    by_contra! h
    exact hYinf ((sinks_finite _).subset h)
  obtain ⟨z,hz,hzs⟩ := hex
  obtain ⟨q,hq,ht⟩ := hc.pure.backward_limit (Set.disjoint_left.mp hc.neutralFree (hYX hz)) hzs
  have hqY : q ∈ Y := isClosed_closure.mem_of_tendsto ht
    (Eventually.of_forall fun n => mapsTo_pow hYci n hz)
  refine ⟨Function.update S i q,tupleOrbitClosure_mono hS (update_mem_tupleOrbitClosure S i hqY),
    ?_,⟨j,?_⟩,⟨i,?_⟩⟩
  · intro k
    by_cases hk : k = i
    · subst k
      simpa only [Function.update_self] using sources_subset_activeFixed (c : V) hq
    · rw [Function.update_of_ne hk]
      exact sinks_subset_activeFixed _ (hSs k).2
  · simpa only [Function.update_of_ne hji] using (hSs j).2
  · simpa only [Function.update_self] using hq

end Trichotomy
