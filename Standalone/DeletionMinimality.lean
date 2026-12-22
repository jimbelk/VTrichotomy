import SignedTuples
import MinimalActions

namespace Trichotomy
open Set Filter
open scoped Pointwise Topology

/-- All minimal nonempty closed invariant subsets of Y. -/
def minimalPieces (D : Subgroup V) (Y : Set Cantor) :=
  {B : Set Cantor // B ⊆ Y ∧ MinimalAction D B}

def minimalUnion (D : Subgroup V) (Y : Set Cantor) : Set Cantor :=
  ⋃ B : minimalPieces D Y, B.val

theorem minimalUnion_subset (D : Subgroup V) (Y : Set Cantor) : minimalUnion D Y ⊆ Y := by
  intro x hx
  obtain ⟨B,hB⟩ := mem_iUnion.mp hx
  exact B.property.1 hB

theorem minimalUnion_invariant (D : Subgroup V) (Y : Set Cantor) :
    InvariantSet D (minimalUnion D Y) := by
  intro d x hx
  obtain ⟨B,hB⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨B,B.property.2.invariant d hB⟩

theorem minimalPieces_finite {D : Subgroup V} {Y : Set Cantor} {a : D}
    (ha : Pure (a : V)) (hNF : Disjoint Y (identityLocus (a : V)))
    (hInf : ∀ x ∈ Y, (MulAction.orbit D x).Infinite) : Finite (minimalPieces D Y) := by
  classical
  have hex (B : minimalPieces D Y) : ∃ q ∈ B.val, q ∈ sinks (a : V) := by
    obtain ⟨x,hx⟩ := B.property.2.nonempty
    have hi : B.val.Infinite := (hInf x (B.property.1 hx)).mono
      (orbit_subset_of_invariant B.property.2.invariant hx)
    exact (ha.both_signs B.property.2.closed hi
      (B.property.2.invariant a) (B.property.2.invariant a⁻¹)
      (hNF.mono_left B.property.1)).1
  choose q hq hqs using hex
  let _ := (sinks_finite (a : V)).to_subtype
  let f : minimalPieces D Y → sinks (a : V) := fun B => ⟨q B,hqs B⟩
  apply Finite.of_injective f
  intro A B he
  apply Subtype.ext
  exact A.property.2.eq_of_mem B.property.2 (hq A) (by
    have hh : q A = q B := congrArg Subtype.val he
    rw [hh]
    exact hq B)

theorem minimalUnion_closed {D : Subgroup V} {Y : Set Cantor} {a : D}
    (ha : Pure (a : V)) (hNF : Disjoint Y (identityLocus (a : V)))
    (hInf : ∀ x ∈ Y, (MulAction.orbit D x).Infinite) :
    IsClosed (minimalUnion D Y) := by
  let _ := minimalPieces_finite ha hNF hInf
  exact isClosed_iUnion_of_finite fun B => B.property.2.closed

/-- A normalizer maps minimal D-sets to minimal D-sets. -/
theorem MinimalAction.normalizer_image {D : Subgroup V} {B : Set Cantor}
    (hB : MinimalAction D B) {c : V}
    (hn : ∀ d ∈ D, c*d*c⁻¹ ∈ D) (hn' : ∀ d ∈ D, c⁻¹*d*c ∈ D) :
    MinimalAction D ((c • ·) '' B) := by
  have hC := (hB.closed.isCompact.image (continuous_action c)).isClosed
  have hI : InvariantSet D ((c • ·) '' B) := by
    rintro d _ ⟨x,hx,rfl⟩
    let e : D := ⟨c⁻¹*d*c,hn' d d.property⟩
    refine ⟨(e : V) • x,hB.invariant e hx,?_⟩
    change c • ((c⁻¹*(d : V)*c) • x) = (d : V) • (c • x)
    simp only [mul_smul,smul_inv_smul]
  refine ⟨hC,hB.nonempty.image _,hI,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply Subset.antisymm (orbitClosure_subset_of_invariant hI hC ⟨x,hx,rfl⟩)
  have hm : MapsTo (c • ·) (MulAction.orbit D x) (MulAction.orbit D (c • x)) := by
    rintro _ ⟨d,rfl⟩
    let e : D := ⟨c*d*c⁻¹,hn d d.property⟩
    refine ⟨e,?_⟩
    change (c*(d : V)*c⁻¹) • (c • x) = c • ((d : V) • x)
    simp only [mul_smul,inv_smul_smul]
  rintro _ ⟨y,hy,rfl⟩
  apply hm.closure (continuous_action c)
  rwa [hB.dense x hx]

theorem minimalUnion_normalizer {D : Subgroup V} {Y : Set Cantor} {c : V}
    (hc : MapsTo (c • ·) Y Y) (hn : ∀ d ∈ D, c*d*c⁻¹ ∈ D)
    (hn' : ∀ d ∈ D, c⁻¹*d*c ∈ D) :
    MapsTo (c • ·) (minimalUnion D Y) (minimalUnion D Y) := by
  intro x hx
  obtain ⟨B,hB⟩ := mem_iUnion.mp hx
  let B' : minimalPieces D Y := ⟨(c • ·) '' B.val,
    by rintro _ ⟨z,hz,rfl⟩; exact hc (B.property.1 hz),
    B.property.2.normalizer_image hn hn'⟩
  exact mem_iUnion.mpr ⟨B',x,hB,rfl⟩

theorem orbitTuple_subset_of_le {D G : Subgroup V} (hDG : D ≤ G) {ι : Type*}
    (T : ι → Cantor) : tupleOrbit D T ⊆ tupleOrbit G T := by
  rintro _ ⟨d,rfl⟩
  exact ⟨⟨d,hDG d.property⟩,rfl⟩

/-- If an orbit closure starts at a separated sink and is preserved by the
normalizing pure element, the minimal-piece union contains that sink.
The finite endpoint tuple forces surjectivity onto the relative sink set. -/
theorem minimal_of_sink_orbitClosure {G D : Subgroup V} (hDG : D ≤ G)
    {X Y : Set Cantor} {c : G} (hc : MinEndpoints G X c)
    (hX : IsClosed X) (hXI : InvariantSet G X)
    (hInfX : ∀ x ∈ X, (MulAction.orbit G x).Infinite)
    (hY : IsClosed Y) (hYI : InvariantSet D Y) (hYX : Y ⊆ X)
    (hInfY : ∀ x ∈ Y, (MulAction.orbit D x).Infinite)
    (hCY : MapsTo ((c : V) • ·) Y Y) (hCY' : MapsTo ((c : V)⁻¹ • ·) Y Y)
    (hn : ∀ d ∈ D, (c : V)*d*(c : V)⁻¹ ∈ D)
    (hn' : ∀ d ∈ D, (c : V)⁻¹*d*(c : V) ∈ D)
    {x : Cantor} (hx : x ∈ Y ∩ sinks (c : V))
    (hYeq : Y = closure (MulAction.orbit D x)) : MinimalAction D Y := by
  classical
  obtain ⟨a,ha,hNF,_⟩ := normalized_exists_neutralFree D hc.pure hY ⟨x,hx.1⟩
    (fun d hd => hYI ⟨d,hd⟩) hCY hCY' hInfY
    (hc.neutralFree.mono_left hYX) hn
  let B := minimalUnion D Y
  have hBc : IsClosed B := minimalUnion_closed ha hNF hInfY
  have hBI : InvariantSet D B := minimalUnion_invariant D Y
  have hBY : B ⊆ Y := minimalUnion_subset D Y
  have hCB : MapsTo ((c : V) • ·) B B := minimalUnion_normalizer hCY hn hn'
  let P := Y ∩ sinks (c : V)
  let _ : Finite P := ((sinks_finite _).subset inter_subset_right).to_subtype
  let p : P → Cantor := Subtype.val
  let Ω := closure (tupleOrbit D p)
  obtain ⟨Z,hZΩ,hZ⟩ := exists_minimalAction (H := D) (Y := Ω)
    isClosed_closure ⟨p,subset_closure (mem_tupleOrbit_self D p)⟩
    (tupleOrbitClosure_invariant D p)
  obtain ⟨W,hWZ⟩ := hZ.nonempty
  have hW (i : P) : W i ∈ B := by
    let f : (P → Cantor) → Cantor := fun S => S i
    have hmin : MinimalAction D (f '' Z) :=
      hZ.image hZ.closed.isCompact (continuous_apply i) (fun d S => rfl)
    have hsub : f '' Z ⊆ Y := by
      rintro _ ⟨S,hS,rfl⟩
      have hm : MapsTo f (tupleOrbit D p) Y := by
        rintro _ ⟨d,rfl⟩
        exact hYI d i.property.1
      simpa only [hY.closure_eq] using hm.closure (continuous_apply i) (hZΩ hS)
    exact mem_iUnion.mpr ⟨⟨f '' Z,hsub,hmin⟩,W,hWZ,rfl⟩
  have hWΩ : W ∈ closure (tupleOrbit G p) := closure_mono (orbitTuple_subset_of_le hDG p) (hZΩ hWZ)
  obtain ⟨t,ht⟩ := finiteSet_displacement_on (H := D) (E := Set.range W) (F := sources (c : V))
    (by rintro _ ⟨i,rfl⟩; exact hInfY _ (hBY (hW i))) (Set.finite_range _) (sources_finite _)
  let W' : P → Cantor := fun i => (t : V) • W i
  have hW'B i : W' i ∈ B := hBI t (hW i)
  have hW'Ω : W' ∈ closure (tupleOrbit G p) :=
    tupleOrbitClosure_invariant G p (⟨t,hDG t.property⟩ : G) hWΩ
  have hWr i : W' i ∉ sources (c : V) := Set.disjoint_left.mp ht
    (show t • W i ∈ t • Set.range W from ⟨W i,⟨i,rfl⟩,rfl⟩)
  have hex (i : P) : ∃ q ∈ B ∩ sinks (c : V),
      Tendsto (fun n : ℕ => (c : V)^n • W' i) atTop (𝓝 q) := by
    obtain ⟨q,hq,hlim⟩ := hc.pure.forward_limit
      (Set.disjoint_left.mp hc.neutralFree (hYX (hBY (hW'B i)))) (hWr i)
    exact ⟨q,⟨hBc.mem_of_tendsto hlim (Eventually.of_forall fun n => mapsTo_pow hCB n (hW'B i)),hq⟩,hlim⟩
  choose S hS hlim using hex
  have hSΩ : S ∈ closure (tupleOrbit G p) :=
    tupleOrbitClosure_mono hW'Ω (tuple_limit_mem_closure c.property (tendsto_pi_nhds.mpr hlim))
  have hi := hc.sink_separation hX hXI hInfX (fun i : P => ⟨hYX i.property.1,i.property.2⟩)
    Subtype.val_injective hSΩ
  let f : P → P := fun i => ⟨S i,hBY (hS i).1,(hS i).2⟩
  have hf : Function.Injective f := fun i j he => hi (congrArg Subtype.val he)
  have hs := (hf.bijective_of_nat_card_le (le_refl (Nat.card P))).2
  obtain ⟨i,hi'⟩ := hs ⟨x,hx⟩
  have hxB : x ∈ B := by
    have he : S i = x := congrArg Subtype.val hi'
    rw [← he]
    exact (hS i).1
  obtain ⟨A,hA⟩ := mem_iUnion.mp hxB
  have he := A.property.2.dense x hA
  rw [← hYeq] at he
  rw [he]
  exact A.property.2

/-- The source version follows by inversion; no new minimality argument. -/
theorem minimal_of_source_orbitClosure {G D : Subgroup V} (hDG : D ≤ G)
    {X Y : Set Cantor} {c : G} (hc : MinEndpoints G X c)
    (hX : IsClosed X) (hXI : InvariantSet G X)
    (hInfX : ∀ x ∈ X, (MulAction.orbit G x).Infinite)
    (hY : IsClosed Y) (hYI : InvariantSet D Y) (hYX : Y ⊆ X)
    (hInfY : ∀ x ∈ Y, (MulAction.orbit D x).Infinite)
    (hCY : MapsTo ((c : V) • ·) Y Y) (hCY' : MapsTo ((c : V)⁻¹ • ·) Y Y)
    (hn : ∀ d ∈ D, (c : V)*d*(c : V)⁻¹ ∈ D)
    (hn' : ∀ d ∈ D, (c : V)⁻¹*d*(c : V) ∈ D)
    {x : Cantor} (hx : x ∈ Y ∩ sources (c : V))
    (hYeq : Y = closure (MulAction.orbit D x)) : MinimalAction D Y := by
  apply minimal_of_sink_orbitClosure hDG hc.inv hX hXI hInfX hY hYI hYX hInfY hCY'
  · simpa only [Subgroup.coe_inv,inv_inv] using hCY
  · simpa only [Subgroup.coe_inv,inv_inv] using hn'
  · simpa only [Subgroup.coe_inv,inv_inv] using hn
  · simpa only [Subgroup.coe_inv,sinks_inv] using hx
  · exact hYeq

end Trichotomy
