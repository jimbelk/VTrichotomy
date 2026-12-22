import DeletionObstruction
import EndpointSeparation

namespace Trichotomy
open Set Filter
open scoped Pointwise Topology

/-- Coordinatewise limits of positive iterates of a pure element. Fixed
coordinates remain unchanged, and active coordinates limit to endpoints. -/
theorem Pure.tuple_limit {c : V} (hc : Pure c) {ι : Type*} (T : ι → Cantor) :
    ∃ S : ι → Cantor, Tendsto (fun n : ℕ => fun j => c^n • T j) atTop (𝓝 S) ∧
      (∀ j, c • S j = S j) ∧ (∀ j, c • T j = T j → S j = T j) ∧
      (∀ j, T j ∉ identityLocus c → S j ∈ activeFixed c) := by
  classical
  have hex (j : ι) : ∃ q : Cantor, Tendsto (fun n : ℕ => c^n • T j) atTop (𝓝 q) ∧
      c • q = q ∧ (c • T j = T j → q = T j) ∧
      (T j ∉ identityLocus c → q ∈ activeFixed c) := by
    by_cases hj : c • T j = T j
    · exact ⟨T j,by simpa only [pow_smul_of_fixed hj] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => T j) atTop (𝓝 (T j))),
        hj,fun _ => rfl,fun ha => ⟨hj,ha⟩⟩
    · obtain ⟨q,hq,hlim⟩ := hc.forward_limit_of_nonfixed hj
      exact ⟨q,hlim,hq.1,fun h => False.elim (hj h),fun _ => sinks_subset_activeFixed _ hq⟩
  choose S hlim hfix hstay hact using hex
  exact ⟨S,tendsto_pi_nhds.mpr hlim,hfix,hstay,hact⟩

theorem tuple_limit_mem_closure {G : Subgroup V} {c : V} (hc : c ∈ G)
    {ι : Type*} {T S : ι → Cantor}
    (ht : Tendsto (fun n : ℕ => fun j => c^n • T j) atTop (𝓝 S)) :
    S ∈ closure (tupleOrbit G T) :=
  isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun n =>
    subset_closure ⟨⟨c^n,G.pow_mem hc n⟩,rfl⟩)

theorem deletion_orbit_subset {G : Subgroup V} {ι : Type*} (T : ι → Cantor)
    (i : ι) (x : Cantor) : MulAction.orbit (deletion G T i) x ⊆ MulAction.orbit G x := by
  rintro _ ⟨d,rfl⟩
  exact ⟨⟨d,deletion_le G T i d.property⟩,rfl⟩

theorem BoundedGeneration.exists_pure_active_of_infinite_orbit {G : Subgroup V} {L : ℕ}
    (hBG : BoundedGeneration G L) (hL : 0 < L) {x : Cantor}
    (hx : (MulAction.orbit G x).Infinite) :
    ∃ c ∈ G, Pure c ∧ x ∉ identityLocus c := by
  by_contra! h
  have hN : x ∈ globalNeutral G := mem_globalNeutral.mpr h
  exact hx (hBG.finite_orbit_on_neutralCylinder hL hN (mem_prefix x (neutralD L)))

theorem BoundedGeneration.exists_pure_ne_one_of_infinite {G : Subgroup V} {L : ℕ}
    (hBG : BoundedGeneration G L) (hL : 0 < L) (hG : Infinite G) :
    ∃ c ∈ G, Pure c ∧ c ≠ 1 := by
  by_contra! h
  have hN : globalNeutral G = univ := by
    ext x
    simp only [mem_univ,iff_true,mem_globalNeutral]
    intro c hg hp
    rw [h c hg hp]
    exact mem_germKernel.mp ((germKernel G x).one_mem)
  exact (not_infinite_iff_finite.mpr (hBG.finite_of_globalNeutral_univ hL hN)) hG

theorem ShortestTuple.no_finite_orbit_of_active {G : Subgroup V}
    {M : Set Cantor} {r : ℕ} {T : Fin r → Cantor}
    (hT : ShortestTuple G M T) (hr : 1 < r) (hZ : NoZ2 G)
    {c : V} (hc : c ∈ G) (hp : Pure c)
    (hM : IsClosed M) (hI : InvariantSet G M)
    {i j : Fin r} (hij : j ≠ i) (hj : T j ∉ identityLocus c)
    (hi : (MulAction.orbit G (T i)).Finite) : False := by
  obtain ⟨S,hs,hfix,hstay,hact⟩ := hp.tuple_limit T
  have hST := hT.of_mem_orbitClosure hM hI (tuple_limit_mem_closure hc hs)
  have he : S i = T i := hstay i (hp.fixed_of_finite_group_orbit hc hi)
  have hd : displacement c (S j) ≠ 0 := by
    intro hz
    exact (hact j hj).2 ((mem_identityLocus_iff_fixed_and_zero c (S j)).mpr ⟨hfix j,hz⟩)
  have hinf := deletion_orbits_infinite hZ hST.finite_kernel (hST.deletion_infinite hr i)
    hc hfix hij hd (subset_closure (show S i ∈ MulAction.orbit (deletion G S i) (S i) from MulAction.mem_orbit_self (S i)))
  apply hinf
  apply (hi.subset (by rw [← he]; exact deletion_orbit_subset S i (S i)))

/-- Every coordinate of every shortest tuple of length at least two has
infinite G-orbit, assuming no embedded Z². -/
theorem ShortestTuple.infinite_orbits {G : Subgroup V} {M : Set Cantor} {r : ℕ}
    {T : Fin r → Cantor} (hT : ShortestTuple G M T) (hr : 1 < r) (hZ : NoZ2 G)
    (hG : G.FG) (hM : IsClosed M) (hI : InvariantSet G M) :
    ∀ i, (MulAction.orbit G (T i)).Infinite := by
  classical
  obtain ⟨L,hL,hBG⟩ := exists_boundedGeneration hG
  intro i
  by_contra hi
  have hif : (MulAction.orbit G (T i)).Finite := Set.not_infinite.mp hi
  by_cases hall : ∀ j, (MulAction.orbit G (T j)).Finite
  · have hinf : Infinite G := by
      let _ := hT.deletion_infinite hr i
      exact Infinite.of_injective (fun d : deletion G T i => (⟨d,deletion_le G T i d.property⟩ : G))
        (fun a b he => Subtype.ext (congrArg (fun x : G => (x : V)) he))
    obtain ⟨c,hc,hp,hne⟩ := hBG.exists_pure_ne_one_of_infinite hL hinf
    have hex : ∃ j, T j ∉ identityLocus c := by
      by_contra! hh
      let _ := hT.finite_kernel
      let a : jointKernel G T := ⟨⟨c,hc⟩,mem_jointKernel.mpr hh⟩
      exact hp.not_isOfFinOrder_of_ne_one hne
        (G.subtype_injective.isOfFinOrder_iff.mpr
          ((jointKernel G T).subtype_injective.isOfFinOrder_iff.mpr (isOfFinOrder_of_finite a)))
    obtain ⟨j,hj⟩ := hex
    have hne' : ∃ k : Fin r, j ≠ k := by
      by_contra! hh
      have h0 := hh ⟨0,by omega⟩
      have h1 := hh ⟨1,hr⟩
      have he : (0 : ℕ) = 1 := congrArg Fin.val (h0.symm.trans h1)
      omega
    obtain ⟨k,hk⟩ := hne'
    exact hT.no_finite_orbit_of_active hr hZ hc hp hM hI hk hj (hall k)
  · push Not at hall
    obtain ⟨j,hj⟩ := hall
    have hjinf : (MulAction.orbit G (T j)).Infinite := Set.not_finite.mp hj
    have hij : j ≠ i := fun he => hj (he ▸ hif)
    obtain ⟨c,hc,hp,ha⟩ := hBG.exists_pure_active_of_infinite_orbit hL hjinf
    exact hT.no_finite_orbit_of_active hr hZ hc hp hM hI hij ha hif

/-- All coordinate projections of the compact diagonal orbit closure. -/
def tupleCoordinateSet (G : Subgroup V) {ι : Type*} (T : ι → Cantor) : Set Cantor :=
  ⋃ i, (fun S : ι → Cantor => S i) '' closure (tupleOrbit G T)

theorem tupleCoordinateSet_closed {G : Subgroup V} {ι : Type*} [Finite ι] (T : ι → Cantor) :
    IsClosed (tupleCoordinateSet G T) :=
  isClosed_iUnion_of_finite fun i => (isClosed_closure.isCompact.image (continuous_apply i)).isClosed

theorem tupleCoordinateSet_invariant {G : Subgroup V} {ι : Type*} (T : ι → Cantor) :
    InvariantSet G (tupleCoordinateSet G T) := by
  intro g x hx
  obtain ⟨i,S,hS,rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i,g • S,tupleOrbitClosure_invariant G T g hS,rfl⟩

theorem tupleCoordinateSet_mem {G : Subgroup V} {ι : Type*} {T S : ι → Cantor}
    (hS : S ∈ closure (tupleOrbit G T)) (i : ι) : S i ∈ tupleCoordinateSet G T :=
  mem_iUnion.mpr ⟨i,S,hS,rfl⟩

theorem ShortestTuple.coordinateSet_infinite_orbits {G : Subgroup V} {M : Set Cantor} {r : ℕ}
    {T : Fin r → Cantor} (hT : ShortestTuple G M T) (hr : 1 < r) (hZ : NoZ2 G)
    (hG : G.FG) (hM : IsClosed M) (hI : InvariantSet G M) :
    ∀ x ∈ tupleCoordinateSet G T, (MulAction.orbit G x).Infinite := by
  intro x hx
  obtain ⟨i,S,hS,rfl⟩ := mem_iUnion.mp hx
  exact (hT.of_mem_orbitClosure hM hI hS).infinite_orbits hr hZ hG hM hI i

end Trichotomy
