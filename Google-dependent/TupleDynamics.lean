import DisjointEndpointCover
import LamplighterAlgebra

/-! Compact diagonal orbits and shortest tuples (M6). All germ kernels are
ambient, not germs for the relative action on the invariant set. -/
namespace Trichotomy
open Set Filter
open scoped Pointwise Topology

instance cantorContinuousConstSMul : ContinuousConstSMul V Cantor := ⟨continuous_action⟩
instance subgroupCantorContinuousConstSMul (G : Subgroup V) : ContinuousConstSMul G Cantor :=
  ⟨fun g => continuous_action (g : V)⟩
instance subgroupTupleContinuousConstSMul (G : Subgroup V) (ι : Type*) : ContinuousConstSMul G (ι → Cantor) :=
  ⟨fun g => continuous_pi fun i => (continuous_action (g : V)).comp (continuous_apply i)⟩

/-- Invariance under every element of the acting group. -/
def InvariantSet (H : Type*) [Group H] {X : Type*} [MulAction H X] (S : Set X) : Prop :=
  ∀ h : H, MapsTo (h • ·) S S

theorem orbit_invariant {H X : Type*} [Group H] [MulAction H X] (x : X) :
    InvariantSet H (MulAction.orbit H x) := by
  rintro h _ ⟨k,rfl⟩
  exact ⟨h*k,mul_smul h k x⟩

theorem InvariantSet.closure {H X : Type*} [Group H] [MulAction H X]
    [TopologicalSpace X] [ContinuousConstSMul H X] {S : Set X}
    (hS : InvariantSet H S) : InvariantSet H (closure S) :=
  fun h => (hS h).closure (continuous_const_smul h)

theorem orbit_subset_of_invariant {H X : Type*} [Group H] [MulAction H X]
    {S : Set X} (hS : InvariantSet H S) {x : X} (hx : x ∈ S) :
    MulAction.orbit H x ⊆ S := by
  rintro _ ⟨g,rfl⟩
  exact hS g hx

theorem orbitClosure_subset_of_invariant {H X : Type*} [Group H] [MulAction H X]
    [TopologicalSpace X] {S : Set X} (hS : InvariantSet H S) (hc : IsClosed S)
    {x : X} (hx : x ∈ S) : closure (MulAction.orbit H x) ⊆ S :=
  closure_minimal (orbit_subset_of_invariant hS hx) hc

theorem tupleOrbit_eq_orbit (G : Subgroup V) {ι : Type*} (T : ι → Cantor) :
    tupleOrbit G T = MulAction.orbit G T := rfl

theorem tupleOrbitClosure_invariant (G : Subgroup V) {ι : Type*} (T : ι → Cantor) :
    InvariantSet G (closure (tupleOrbit G T)) := by
  rw [tupleOrbit_eq_orbit]
  exact (orbit_invariant T).closure

theorem mem_tupleOrbit_self (G : Subgroup V) {ι : Type*} (T : ι → Cantor) :
    T ∈ tupleOrbit G T := by
  refine ⟨1,?_⟩
  funext i
  simp

/-- A shortest nonempty tuple in a prescribed set having finite joint kernel. -/
structure ShortestTuple (G : Subgroup V) (M : Set Cantor) {r : ℕ} (T : Fin r → Cantor) : Prop where
  positive : 0 < r
  mem : ∀ i, T i ∈ M
  finite_kernel : Finite (jointKernel G T)
  shortest : ∀ n : ℕ, 0 < n → ∀ S : Fin n → Cantor,
    (∀ i, S i ∈ M) → Finite (jointKernel G S) → r ≤ n

theorem exists_shortestTuple {G : Subgroup V} {M : Set Cantor}
    (h : ∃ r : ℕ, 0 < r ∧ ∃ T : Fin r → Cantor,
      (∀ i, T i ∈ M) ∧ Finite (jointKernel G T)) :
    ∃ r : ℕ, ∃ T : Fin r → Cantor, ShortestTuple G M T := by
  classical
  obtain ⟨hp,T,hM,hK⟩ := Nat.find_spec h
  exact ⟨Nat.find h,T,⟨hp,hM,hK,fun n hn S hSM hSK =>
    Nat.find_min' h ⟨hn,S,hSM,hSK⟩⟩⟩

theorem ShortestTuple.of_mem_orbitClosure {G : Subgroup V} {M : Set Cantor} {r : ℕ}
    {T T' : Fin r → Cantor} (h : ShortestTuple G M T) (hM : IsClosed M)
    (hI : InvariantSet G M) (hT' : T' ∈ closure (tupleOrbit G T)) :
    ShortestTuple G M T' := by
  refine ⟨h.positive,?_,(jointKernel_persistence hT' h.finite_kernel).1,h.shortest⟩
  intro i
  have ht : MapsTo (fun S : Fin r → Cantor => S i) (tupleOrbit G T) M := by
    rintro _ ⟨g,rfl⟩
    exact hI g (h.mem i)
  simpa only [hM.closure_eq] using ht.closure (continuous_apply i) hT'

/-- Kernel computed as a subgroup of the ambient V. -/
def ambientTupleKernel (G : Subgroup V) {ι : Type*} (T : ι → Cantor) : Subgroup V :=
  (jointKernel G T).map G.subtype

theorem mem_ambientTupleKernel {G : Subgroup V} {ι : Type*} {T : ι → Cantor} {g : V} :
    g ∈ ambientTupleKernel G T ↔ g ∈ G ∧ ∀ i, T i ∈ identityLocus g := by
  constructor
  · rintro ⟨h,hh,rfl⟩
    exact ⟨h.property,mem_jointKernel.mp hh⟩
  · rintro ⟨hg,hh⟩
    exact ⟨⟨g,hg⟩,mem_jointKernel.mpr hh,rfl⟩

theorem ambientTupleKernel_finite_iff (G : Subgroup V) {ι : Type*} (T : ι → Cantor) :
    Finite (ambientTupleKernel G T) ↔ Finite (jointKernel G T) := by
  let f := G.subtype.subgroupMap (jointKernel G T)
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun y : ambientTupleKernel G T => (y : V)) hab
  exact ⟨fun h => @Finite.of_injective _ _ h f hi,
    fun h => @Finite.of_surjective _ _ h f (G.subtype.subgroupMap_surjective _)⟩

/-- The deletion subgroup is still a subgroup of V, so all previous dynamical
results for subgroups of V remain available. -/
def deletion (G : Subgroup V) {ι : Type*} (T : ι → Cantor) (i : ι) : Subgroup V :=
  ambientTupleKernel G (fun j : {j : ι // j ≠ i} => T j.val)

theorem mem_deletion {G : Subgroup V} {ι : Type*} {T : ι → Cantor} {i : ι} {g : V} :
    g ∈ deletion G T i ↔ g ∈ G ∧ ∀ j ≠ i, T j ∈ identityLocus g := by
  rw [deletion,mem_ambientTupleKernel]
  exact and_congr_right (fun _ => ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j j.property⟩)

theorem deletion_le (G : Subgroup V) {ι : Type*} (T : ι → Cantor) (i : ι) :
    deletion G T i ≤ G := fun _ h => (mem_deletion.mp h).1

theorem deletion_fixed {G : Subgroup V} {ι : Type*} {T : ι → Cantor} {i j : ι}
    (hij : j ≠ i) (g : deletion G T i) : (g : V) • T j = T j :=
  smul_eq_of_mem_identityLocus ((mem_deletion.mp g.property).2 j hij)

theorem card_delete_index {r : ℕ} (i : Fin r) :
    Nat.card {j : Fin r // j ≠ i} = r-1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = i)]
  simp

theorem ShortestTuple.deletion_infinite {G : Subgroup V} {M : Set Cantor} {r : ℕ}
    {T : Fin r → Cantor} (h : ShortestTuple G M T) (hr : 1 < r) (i : Fin r) :
    Infinite (deletion G T i) := by
  classical
  by_contra hn
  have hf : Finite (deletion G T i) := not_infinite_iff_finite.mp hn
  let e := Finite.equivFin {j : Fin r // j ≠ i}
  let S : Fin (Nat.card {j : Fin r // j ≠ i}) → Cantor := fun j => T (e.symm j).val
  have he : ambientTupleKernel G S = deletion G T i := by
    ext g
    rw [mem_ambientTupleKernel,mem_deletion]
    exact and_congr_right fun _ => ⟨fun hh j hj => by simpa [S] using hh (e ⟨j,hj⟩),
      fun hh j => hh (e.symm j).val (e.symm j).property⟩
  have hfin : Finite (ambientTupleKernel G S) := he ▸ hf
  have hle := h.shortest _ (by rw [card_delete_index]; omega) S
    (fun j => h.mem _) ((ambientTupleKernel_finite_iff _ _).mp hfin)
  rw [card_delete_index] at hle
  omega

theorem ShortestTuple.injective {G : Subgroup V} {M : Set Cantor} {r : ℕ}
    {T : Fin r → Cantor} (h : ShortestTuple G M T) : Function.Injective T := by
  intro i j hij
  by_contra hne
  have hr : 1 < r := by
    by_contra hn
    apply hne
    apply Fin.ext
    omega
  have he : deletion G T i = ambientTupleKernel G T := by
    ext g
    rw [mem_deletion,mem_ambientTupleKernel]
    refine and_congr_right fun _ => ⟨fun hh k => ?_,fun hh k _ => hh k⟩
    by_cases hk : k = i
    · rw [hk,hij]
      exact hh j (Ne.symm hne)
    · exact hh k hk
  have hi := h.deletion_infinite hr i
  rw [he] at hi
  exact (not_infinite_iff_finite.mpr ((ambientTupleKernel_finite_iff _ _).mpr h.finite_kernel)) hi

/-- Replacing one coordinate along the closure of its deletion orbit keeps
the tuple in its original diagonal orbit closure. -/
theorem update_mem_tupleOrbitClosure {G : Subgroup V} {ι : Type*} [DecidableEq ι]
    (T : ι → Cantor) (i : ι) {z : Cantor}
    (hz : z ∈ closure (MulAction.orbit (deletion G T i) (T i))) :
    Function.update T i z ∈ closure (tupleOrbit G T) := by
  have hc : Continuous (Function.update T i) :=
    by
      apply continuous_pi
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        exact continuous_id
      · simpa only [Function.update_of_ne hj] using
          (continuous_const : Continuous (fun _ : Cantor => T j))
  have hm : MapsTo (Function.update T i) (MulAction.orbit (deletion G T i) (T i))
      (tupleOrbit G T) := by
    rintro _ ⟨g,rfl⟩
    refine ⟨⟨g,deletion_le G T i g.property⟩,?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      rfl
    · simp [Function.update_of_ne hj,deletion_fixed hj g]
  exact hm.closure hc hz

theorem germKernel_deletion_finite {G : Subgroup V} {ι : Type*} [Finite ι] [DecidableEq ι]
    {T : ι → Cantor} (hT : Finite (jointKernel G T)) (i : ι) {z : Cantor}
    (hz : z ∈ closure (MulAction.orbit (deletion G T i) (T i))) :
    Finite (germKernel (deletion G T i) z) := by
  have hf := (jointKernel_persistence (update_mem_tupleOrbitClosure T i hz) hT).1
  let _ := hf
  let f : germKernel (deletion G T i) z → jointKernel G (Function.update T i z) := fun g =>
    ⟨⟨g,deletion_le G T i (g : deletion G T i).property⟩,by
      apply mem_jointKernel.mpr
      intro j
      by_cases hj : j = i
      · subst j
        simpa using (mem_germKernel.mp g.property)
      · rw [Function.update_of_ne hj]
        exact (mem_deletion.mp (g : deletion G T i).property).2 j hj⟩
  exact Finite.of_injective f (by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun y : jointKernel G (Function.update T i z) => ((y : G) : V)) hab)

theorem deletion_stabilizer_virtuallyCyclic {G : Subgroup V} {ι : Type*} [Finite ι] [DecidableEq ι]
    {T : ι → Cantor} (hT : Finite (jointKernel G T)) (i : ι) {z : Cantor}
    (hz : z ∈ closure (MulAction.orbit (deletion G T i) (T i))) :
    Group.IsVirtuallyCyclic (MulAction.stabilizer (deletion G T i) z) := by
  let D := deletion G T i
  let _ := germKernel_deletion_finite hT i hz
  apply virtuallyCyclic_of_finite_ker_to_int
  rw [displacementHom_ker]
  let f : (germKernel D z).comap (MulAction.stabilizer D z).subtype → germKernel D z :=
    fun a => ⟨a,a.property⟩
  exact Finite.of_injective f (by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun y : germKernel D z => (y : D)) hab)

end Trichotomy
