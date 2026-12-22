import EndpointTransitions
import TupleDynamics

namespace Trichotomy
open Set Filter
open scoped Pointwise Topology

noncomputable def endpointCount (X : Set Cantor) (c : V) : ℕ :=
  Nat.card (X ∩ sinks c : Set Cantor) + Nat.card (X ∩ sources c : Set Cantor)

theorem endpointCount_inv (X : Set Cantor) (c : V) :
    endpointCount X c⁻¹ = endpointCount X c := by
  simp [endpointCount,sinks_inv,sources_inv,Nat.add_comm]

/-- Minimize the number of signed relative endpoints among the pure
neutral-free elements of the acting group. -/
structure MinEndpoints (G : Subgroup V) (X : Set Cantor) (c : G) : Prop where
  pure : Pure (c : V)
  neutralFree : Disjoint X (identityLocus (c : V))
  minimal : ∀ a : G, Pure (a : V) → Disjoint X (identityLocus (a : V)) →
    endpointCount X (c : V) ≤ endpointCount X (a : V)

theorem exists_minEndpoints {G : Subgroup V} (hG : G.FG) {X : Set Cantor}
    (hX : IsClosed X) (hNE : X.Nonempty) (hI : InvariantSet G X)
    (hinf : ∀ x ∈ X, (MulAction.orbit G x).Infinite) :
    ∃ c : G, MinEndpoints G X c := by
  classical
  obtain ⟨g,hg,hNF⟩ := exists_pure_neutralFree hG hX hNE hI hinf
  let P (n : ℕ) := ∃ c : G, Pure (c : V) ∧ Disjoint X (identityLocus (c : V)) ∧
    endpointCount X (c : V) = n
  have hex : ∃ n, P n := ⟨_,g,hg,hNF,rfl⟩
  obtain ⟨c,hc,hcn,he⟩ := Nat.find_spec hex
  refine ⟨c,hc,hcn,fun a ha han => ?_⟩
  rw [he]
  exact Nat.find_min' hex ⟨a,ha,han,rfl⟩

theorem MinEndpoints.inv {G : Subgroup V} {X : Set Cantor} {c : G}
    (hc : MinEndpoints G X c) : MinEndpoints G X c⁻¹ := by
  refine ⟨hc.pure.inv,?_,?_⟩
  · simpa only [Subgroup.coe_inv,identityLocus_inv] using hc.neutralFree
  · intro a ha han
    rw [Subgroup.coe_inv,endpointCount_inv]
    exact hc.minimal a ha han

theorem MinEndpoints.transition_injective {G : Subgroup V} {X : Set Cantor} {c : G}
    (hc : MinEndpoints G X c) (hX : IsClosed X) (hI : InvariantSet G X)
    (h : G) (hdis : ∀ a ∈ X ∩ sinks (c : V), (h : V) • a ∉ sources (c : V))
    (α : (X ∩ sinks (c : V) : Set Cantor) → (X ∩ sinks (c : V) : Set Cantor))
    (hα : ∀ a, (h : V) • (a : Cantor) ∈ pointBasin (c : V) (α a)) :
    Function.Injective α := by
  classical
  let A := X ∩ sinks (c : V)
  let R := X ∩ sources (c : V)
  let _ : Finite A := ((sinks_finite c).subset inter_subset_right).to_subtype
  let _ : Finite R := ((sources_finite c).subset inter_subset_right).to_subtype
  have hex (b : R) : ∃ q : R, (h : V)⁻¹ • (b : Cantor) ∈ pointBasin (c : V)⁻¹ q := by
    have hbX : (h : V)⁻¹ • (b : Cantor) ∈ X := hI h⁻¹ b.property.1
    have hbs : (h : V)⁻¹ • (b : Cantor) ∉ sinks (c : V) := by
      intro hh
      have := hdis _ ⟨hbX,hh⟩
      rw [smul_inv_smul] at this
      exact this b.property.2
    obtain ⟨q,hq,ht⟩ := hc.pure.backward_limit (Set.disjoint_left.mp hc.neutralFree hbX) hbs
    refine ⟨⟨q,hX.mem_of_tendsto ht (Eventually.of_forall fun n => mapsTo_pow (hI c⁻¹) n hbX),hq⟩,ht⟩
  choose β hβ using hex
  obtain ⟨n,hn⟩ := (large_power_product_count hc.pure hX hc.neutralFree (hI c)
    (hI h) (hI h⁻¹) α β hdis hα hβ).exists
  obtain ⟨m,hm,hp,hNF,hA,hR⟩ := hn
  have hmin := hc.minimal ((c^n*h)^m) hp hNF
  change Nat.card A + Nat.card R ≤ endpointCount X (((c : V)^n*(h : V))^m) at hmin
  unfold endpointCount at hmin
  change Nat.card (X ∩ sources (((c : V)^n*(h : V))^m) : Set Cantor) ≤ Nat.card R at hR
  have hle : Nat.card A ≤ Nat.card (Set.range α) := by omega
  let f : A → Set.range α := fun a => ⟨α a,⟨a,rfl⟩⟩
  have hsur : Function.Surjective f := by
    rintro ⟨q,a,rfl⟩
    exact ⟨a,rfl⟩
  have hi := (hsur.bijective_of_nat_card_le hle).1
  intro a b hab
  exact hi (Subtype.ext hab)

/-- Separation for a full enumeration of the relative sinks. -/
theorem MinEndpoints.full_sink_separation {G : Subgroup V} {X : Set Cantor} {c : G}
    (hc : MinEndpoints G X c) (hX : IsClosed X) (hI : InvariantSet G X)
    (hinf : ∀ x ∈ X, (MulAction.orbit G x).Infinite)
    {S : (X ∩ sinks (c : V) : Set Cantor) → Cantor}
    (hS : S ∈ closure (tupleOrbit G (Subtype.val : (X ∩ sinks (c : V) : Set Cantor) → Cantor))) :
    Function.Injective S := by
  classical
  let A := X ∩ sinks (c : V)
  let _ : Finite A := ((sinks_finite c).subset inter_subset_right).to_subtype
  have hSX (a : A) : S a ∈ X := by
    have hmap : MapsTo (fun T : A → Cantor => T a) (tupleOrbit G (Subtype.val : A → Cantor)) X := by
      rintro _ ⟨g,rfl⟩
      exact hI g a.property.1
    simpa only [hX.closure_eq] using hmap.closure (continuous_apply a) hS
  obtain ⟨t,ht⟩ := finiteSet_displacement_on (H := G) (E := Set.range S)
    (F := sources (c : V)) (by rintro _ ⟨a,rfl⟩; exact hinf _ (hSX a))
    (Set.finite_range _) (sources_finite _)
  have hta (a : A) : (t : V) • S a ∈ X := hI t (hSX a)
  have htr (a : A) : (t : V) • S a ∉ sources (c : V) :=
    Set.disjoint_left.mp ht (show t • S a ∈ t • Set.range S from ⟨S a,⟨a,rfl⟩,rfl⟩)
  have hex (a : A) : ∃ q : A, (t : V) • S a ∈ pointBasin (c : V) q := by
    obtain ⟨q,hq,hlim⟩ := hc.pure.forward_limit (Set.disjoint_left.mp hc.neutralFree (hta a)) (htr a)
    exact ⟨⟨q,hX.mem_of_tendsto hlim (Eventually.of_forall fun n => mapsTo_pow (hI c) n (hta a)),hq⟩,hlim⟩
  choose α hα using hex
  let O : Set (A → Cantor) := ⋂ a : A,
    (fun T : A → Cantor => (t : V) • T a) ⁻¹' pointBasin (c : V) (α a)
  have hO : IsOpen O := isOpen_iInter_of_finite fun a =>
    (isOpen_pointBasin (α a).property.2).preimage ((continuous_action t).comp (continuous_apply a))
  have hSO : S ∈ O := mem_iInter.mpr hα
  obtain ⟨T,hTO,hTorbit⟩ := (mem_closure_iff.mp hS) O hO hSO
  obtain ⟨g,rfl⟩ := hTorbit
  have hg (a : A) : ((t*g : G) : V) • (a : Cantor) ∈ pointBasin (c : V) (α a) := by
    have hh := mem_iInter.mp hTO a
    change (t : V) • ((g : V) • (a : Cantor)) ∈ pointBasin (c : V) (α a) at hh
    simpa only [Subgroup.coe_mul,mul_smul] using hh
  have hd : ∀ a ∈ X ∩ sinks (c : V), ((t*g : G) : V) • a ∉ sources (c : V) := by
    intro a ha
    exact Set.disjoint_left.mp (pointBasin_disjoint_sources (α ⟨a,ha⟩).property.2) (hg ⟨a,ha⟩)
  have hi := hc.transition_injective hX hI (t*g) hd α hg
  intro a b hab
  apply hi
  apply Subtype.ext
  exact tendsto_nhds_unique (hα a) (by rw [hab]; exact hα b)

/-- A subtuple is handled by a compact projection of the closure of the full
endpoint orbit, avoiding any use of subsequences. -/
theorem MinEndpoints.sink_separation {G : Subgroup V} {X : Set Cantor} {c : G}
    (hc : MinEndpoints G X c) (hX : IsClosed X) (hI : InvariantSet G X)
    (hinf : ∀ x ∈ X, (MulAction.orbit G x).Infinite)
    {ι : Type*} {T S : ι → Cantor} (hT : ∀ i, T i ∈ X ∩ sinks (c : V))
    (hi : Function.Injective T) (hS : S ∈ closure (tupleOrbit G T)) :
    Function.Injective S := by
  let A := X ∩ sinks (c : V)
  let e : ι → A := fun i => ⟨T i,hT i⟩
  let φ : (A → Cantor) → (ι → Cantor) := fun W i => W (e i)
  let Ω := closure (tupleOrbit G (Subtype.val : A → Cantor))
  have hφ : Continuous φ := continuous_pi fun i => continuous_apply (e i)
  have hclosed : IsClosed (φ '' Ω) := (isClosed_closure.isCompact.image hφ).isClosed
  have hsub : tupleOrbit G T ⊆ φ '' Ω := by
    rintro _ ⟨g,rfl⟩
    exact ⟨fun a => (g : V) • (a : Cantor),subset_closure ⟨g,rfl⟩,rfl⟩
  obtain ⟨W,hW,rfl⟩ := closure_minimal hsub hclosed hS
  have hWi := hc.full_sink_separation hX hI hinf hW
  exact fun i j he => hi (congrArg Subtype.val (hWi he))

theorem MinEndpoints.source_separation {G : Subgroup V} {X : Set Cantor} {c : G}
    (hc : MinEndpoints G X c) (hX : IsClosed X) (hI : InvariantSet G X)
    (hinf : ∀ x ∈ X, (MulAction.orbit G x).Infinite)
    {ι : Type*} {T S : ι → Cantor} (hT : ∀ i, T i ∈ X ∩ sources (c : V))
    (hi : Function.Injective T) (hS : S ∈ closure (tupleOrbit G T)) :
    Function.Injective S := by
  apply hc.inv.sink_separation hX hI hinf _ hi hS
  simpa only [Subgroup.coe_inv,sinks_inv] using hT

end Trichotomy
