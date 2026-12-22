import WanderingSupport
import KernelPersistence
import Mathlib.GroupTheory.Commutator.Basic

namespace Trichotomy
open Set Filter
open scoped Pointwise Topology commutatorElement

/-- A fixed element on an open region has identity germs throughout it. -/
theorem identityLocus_of_open_fix {g : V} {U : Set Cantor} (hU : IsOpen U)
    (hf : ∀ x ∈ U, g • x = x) : U ⊆ identityLocus g := by
  intro x hx
  obtain ⟨B,⟨y,k,rfl⟩,hmem,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hx hU
  have he : PiNat.wordCylinder (initialWord y k) = PiNat.cylinder y k := by
    simp [initialWord,PiNat.wordCylinder_reverse_res]
  exact (mem_identityLocus_iff_fixes_cylinder _ _).mpr
    ⟨initialWord y k,he ▸ hmem,fun z hz => hf z (hsub (he ▸ hz))⟩

theorem sinks_conj (a h : V) : sinks (h*a*h⁻¹) = h • sinks a := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem]
  have he : displacement (h*a*h⁻¹) x = displacement a (h⁻¹ • x) ∨
      a • (h⁻¹ • x) ≠ h⁻¹ • x := by
    by_cases hf : a • (h⁻¹ • x) = h⁻¹ • x
    · left; simpa using displacement_conj_of_fixed h a hf
    · exact Or.inr hf
  have hf : (h*a*h⁻¹) • x = x ↔ a • (h⁻¹ • x) = h⁻¹ • x := by
    simp only [mul_smul]
    constructor
    · intro hfix
      apply MulAction.injective h
      simpa using hfix
    · intro hfix
      rw [hfix,smul_inv_smul]
  change ((h*a*h⁻¹) • x = x ∧ 0 < displacement (h*a*h⁻¹) x) ↔
    (a • (h⁻¹ • x) = h⁻¹ • x ∧ 0 < displacement a (h⁻¹ • x))
  rw [hf]
  constructor <;> rintro ⟨hx,hpos⟩ <;> refine ⟨hx,?_⟩
  · rcases he with he | he
    · rwa [he] at hpos
    · exact False.elim (he hx)
  · rcases he with he | he
    · rwa [he]
    · exact False.elim (he hx)

theorem sources_conj (a h : V) : sources (h*a*h⁻¹) = h • sources a := by
  rw [← sinks_inv,← sinks_inv,show (h*a*h⁻¹)⁻¹ = h*a⁻¹*h⁻¹ by group,sinks_conj]

/-- Endpoints, in the ambient Cantor space, not in a relative invariant set. -/
def endpointKernel (G : Subgroup V) (a : V) : Subgroup G :=
  jointKernel G (fun x : activeFixed a => x.val)

theorem mem_endpointKernel {G : Subgroup V} {a : V} {h : G} :
    h ∈ endpointKernel G a ↔ activeFixed a ⊆ identityLocus (h : V) := by
  constructor
  · intro hm x hx
    exact mem_jointKernel.mp hm ⟨x,hx⟩
  · intro hs
    exact mem_jointKernel.mpr fun x => hs x.property

def pointwiseFixer (G : Subgroup V) (S : Set Cantor) : Subgroup G where
  carrier := {g | ∀ x ∈ S, (g : V) • x = x}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x hx
    change ((g : V)*(h : V)) • x = x
    rw [mul_smul,hh x hx,hg x hx]
  inv_mem' := by
    intro g hg x hx
    change (g : V)⁻¹ • x = x
    calc
      _ = (g : V)⁻¹ • ((g : V) • x) := congrArg ((g : V)⁻¹ • ·) (hg x hx).symm
      _ = x := inv_smul_smul _ _

theorem pointwiseFixer_le_endpointKernel (G : Subgroup V) (a : V) :
    pointwiseFixer G (identityLocus a)ᶜ ≤ endpointKernel G a := by
  intro h hh
  apply mem_endpointKernel.mpr
  have hh' : (identityLocus a)ᶜ ⊆ identityLocus (h : V) :=
    identityLocus_of_open_fix (isClopen_identityLocus a).isClosed.isOpen_compl hh
  exact fun x hx => hh' hx.2

theorem conj_sinks_eq_of_endpointKernel {G : Subgroup V} {a : V} {h : G}
    (hh : h ∈ endpointKernel G a) : sinks ((h : V)*a*(h : V)⁻¹) = sinks a := by
  rw [sinks_conj]
  have hfix (x : Cantor) (hx : x ∈ sinks a) : (h : V) • x = x :=
    smul_eq_of_mem_identityLocus (mem_endpointKernel.mp hh (sinks_subset_activeFixed a hx))
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (h : V) • y ∈ _
    rwa [hfix y hy]
  · intro hx
    exact ⟨x,hx,hfix x hx⟩

theorem conj_sources_eq_of_endpointKernel {G : Subgroup V} {a : V} {h : G}
    (hh : h ∈ endpointKernel G a) : sources ((h : V)*a*(h : V)⁻¹) = sources a := by
  rw [sources_conj]
  have hfix (x : Cantor) (hx : x ∈ sources a) : (h : V) • x = x :=
    smul_eq_of_mem_identityLocus (mem_endpointKernel.mp hh (sources_subset_activeFixed a hx))
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (h : V) • y ∈ _
    rwa [hfix y hy]
  · intro hx
    exact ⟨x,hx,hfix x hx⟩

theorem conj_fixed_displacement_of_endpointKernel {G : Subgroup V} {a : V} {h : G}
    (hh : h ∈ endpointKernel G a) {x : Cantor} (hx : x ∈ activeFixed a) :
    ((h : V)*a*(h : V)⁻¹) • x = x ∧
      displacement ((h : V)*a*(h : V)⁻¹) x = displacement a x := by
  have hf := smul_eq_of_mem_identityLocus (mem_endpointKernel.mp hh hx)
  have he : (h : V)⁻¹ • x = x := by
    calc
      _ = (h : V)⁻¹ • ((h : V) • x) := congrArg ((h : V)⁻¹ • ·) hf.symm
      _ = x := inv_smul_smul _ _
  refine ⟨by rw [mul_smul,mul_smul,he,hx.1,hf],?_⟩
  simpa only [hf] using displacement_conj_of_fixed (h : V) a hx.1

theorem inv_fixed {g : V} {x : Cantor} (hf : g • x = x) : g⁻¹ • x = x := by
  calc
    _ = g⁻¹ • (g • x) := congrArg (g⁻¹ • ·) hf.symm
    _ = x := inv_smul_smul _ _

theorem displacement_inv_of_fixed {g : V} {x : Cantor} (hf : g • x = x) :
    displacement g⁻¹ x = -displacement g x := by
  simpa only [hf] using displacement_inv_image g x

/-- The commutator of two elements fixing a ray has the identity germ there.
No equal-displacement assumption is actually needed at that fixed ray. -/
theorem commutator_identityGerm_of_fixed {a b : V} {x : Cantor}
    (ha : a • x = x) (hb : b • x = x) :
    x ∈ identityLocus (a⁻¹*b⁻¹*a*b) := by
  apply (mem_identityLocus_iff_fixed_and_zero _ _).mpr
  refine ⟨by simp only [mul_smul,ha,hb,inv_fixed ha,inv_fixed hb],?_⟩
  simp only [displacement_mul,ha,hb,inv_fixed hb,
    displacement_inv_of_fixed ha,displacement_inv_of_fixed hb]
  omega

/-- Common forward traps for a pure element and its endpoint-germ conjugate.
Their union lies in the identity locus of the commutator. -/
theorem common_forward_traps {G : Subgroup V} {a : V} {h : G}
    (hh : h ∈ endpointKernel G a) :
    let b := (h : V)*a*(h : V)⁻¹
    let w := a⁻¹*b⁻¹*a*b
    ∃ W : Set Cantor, IsClopen W ∧ sinks a ⊆ W ∧ W ⊆ identityLocus w ∧
      MapsTo (a • ·) W W ∧ MapsTo (b • ·) W W := by
  classical
  dsimp only
  let b := (h : V)*a*(h : V)⁻¹
  let w := a⁻¹*b⁻¹*a*b
  have he (q : sinks a) : (q : Cantor) ∈ identityLocus (h : V) ∩ identityLocus w :=
    ⟨mem_endpointKernel.mp hh (sinks_subset_activeFixed a q.property),
      commutator_identityGerm_of_fixed q.property.1
        (conj_fixed_displacement_of_endpointKernel hh (sinks_subset_activeFixed a q.property)).1⟩
  have hc (q : sinks a) : ∃ u v : Word, (q : Cantor) ∈ PiNat.wordCylinder u ∧
      PiNat.wordCylinder u ⊆ identityLocus (h : V) ∩ identityLocus w ∧
      Branch a u (u++v) := by
    obtain ⟨B,⟨y,k,rfl⟩,hq,hB⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open (he q)
        ((isClopen_identityLocus _).isOpen.inter (isClopen_identityLocus _).isOpen)
    obtain ⟨u,v,hlen,hqu,_,hbr⟩ := sink_trapping q.property k
    have hqy : (q : Cantor) ∈ PiNat.wordCylinder (initialWord y k) := by
      simpa [initialWord,PiNat.wordCylinder_reverse_res] using hq
    have hpre : initialWord y k <+: u := by
      rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hqy hqu with hp | hp
      · exact hp
      · have heq := hp.eq_of_length_le (show (initialWord y k).length ≤ u.length by simpa using hlen)
        rw [heq]
    refine ⟨u,v,hqu,?_ ,hbr⟩
    apply Subset.trans hpre.wordCylinder_subset
    simpa [initialWord,PiNat.wordCylinder_reverse_res] using hB
  choose u v hq hu hbr using hc
  let W := ⋃ q : sinks a, PiNat.wordCylinder (u q)
  let _ : Finite (sinks a) := (sinks_finite a).to_subtype
  refine ⟨W,isClopen_iUnion_of_finite fun q => PiNat.isClopen_wordCylinder _,?_,?_,?_,?_⟩
  · intro x hx; exact mem_iUnion.mpr ⟨⟨x,hx⟩,hq _⟩
  · intro x hx
    obtain ⟨q,hxq⟩ := mem_iUnion.mp hx
    exact (hu q hxq).2
  · exact (trapping_union u v hbr).2
  · intro x hx
    obtain ⟨q,hxq⟩ := mem_iUnion.mp hx
    have hax := (hbr q).extension_mapsTo hxq
    have hfix := smul_eq_of_mem_identityLocus (hu q hxq).1
    have hf' := smul_eq_of_mem_identityLocus (hu q hax).1
    have hbx : b • x = a • x := by
      change ((h : V)*a*(h : V)⁻¹) • x = a • x
      rw [mul_smul,mul_smul,inv_fixed hfix,hf']
    change b • x ∈ W
    rw [hbx]
    exact mem_iUnion.mpr ⟨q,hax⟩


/-- Entrance at one time into a forward invariant set entails entrance at all
larger times. -/
theorem mapsTo_pow_of_ge {g : V} {Q B : Set Cantor} {N n : ℕ}
    (hB : MapsTo (g • ·) B B) (hN : MapsTo (g^N • ·) Q B) (hn : N ≤ n) :
    MapsTo (g^n • ·) Q B := by
  intro x hx
  change g^n • x ∈ B
  rw [← Nat.sub_add_cancel hn,pow_add,mul_smul]
  exact mapsTo_pow hB _ (hN hx)

/-- The literal wandering-support certificate for the endpoint commutator.
The two compact pieces use the common forward traps. -/
theorem endpoint_wandering_certificate {G : Subgroup V} {a : V} (ha : Pure a)
    {h : G} (hh : h ∈ endpointKernel G a) :
    let b := (h : V)*a*(h : V)⁻¹
    let w := a⁻¹*b⁻¹*a*b
    ∃ n : ℕ, 0 < n ∧ ∃ W : Set Cantor, IsClopen W ∧
      Disjoint (ThompsonGroupV.clopenSupport w) W ∧
      MapsTo ((a^n*b^n) • ·) (ThompsonGroupV.clopenSupport w) W ∧
      MapsTo ((a^n*b^n) • ·) W W := by
  dsimp only
  let b := (h : V)*a*(h : V)⁻¹
  let w := a⁻¹*b⁻¹*a*b
  let S := ThompsonGroupV.clopenSupport w
  have hb : Pure b := ha.conj _
  have hs : sinks b = sinks a := conj_sinks_eq_of_endpointKernel hh
  have hr : sources b = sources a := conj_sources_eq_of_endpointKernel hh
  obtain ⟨W,hW,hWS,hWI,ham,hbm⟩ := common_forward_traps hh
  have hdis : Disjoint S W := Set.disjoint_left.mpr fun x hx hxW => hWI hxW hx
  have hP : Disjoint S (activeFixed a) := Set.disjoint_left.mpr fun x hxS hxP =>
    (commutator_identityGerm_of_fixed hxP.1 (conj_fixed_displacement_of_endpointKernel hh hxP).1) hxS
  have hcommon : Disjoint S (identityLocus a ∩ identityLocus b) :=
    Set.disjoint_left.mpr fun x hxS hx =>
      (commutator_identityGerm_of_fixed (smul_eq_of_mem_identityLocus hx.1)
        (smul_eq_of_mem_identityLocus hx.2)) hxS
  let Q₁ := S ∩ (identityLocus b)ᶜ
  let Q₂ := S ∩ identityLocus b
  have hclosedS : IsClosed S := ThompsonGroupV.isClosed_clopenSupport _
  have hQ₁ : IsCompact Q₁ := (hclosedS.inter (isClopen_identityLocus b).isOpen.isClosed_compl).isCompact
  have hQ₂ : IsCompact Q₂ := (hclosedS.inter (isClopen_identityLocus b).isClosed).isCompact
  have hA₂ : Q₂ ⊆ (identityLocus a)ᶜ := fun x hx ha =>
    Set.disjoint_left.mp hcommon hx.1 ⟨ha,hx.2⟩
  have hR₁ : Disjoint Q₁ (sources b) := by
    rw [hr]
    exact hP.mono (inter_subset_left) (sources_subset_activeFixed a)
  have hR₂ : Disjoint Q₂ (sources a) :=
    hP.mono inter_subset_left (sources_subset_activeFixed a)
  obtain ⟨N₁,hN₁⟩ := hb.uniform_entrance hQ₁ inter_subset_right hR₁ hW.isOpen hbm (by rw [hs]; exact hWS)
  obtain ⟨N₂,hN₂⟩ := ha.uniform_entrance hQ₂ hA₂ hR₂ hW.isOpen ham hWS
  let n := max N₁ N₂ + 1
  have hn₁ : N₁ ≤ n := by omega
  have hn₂ : N₂ ≤ n := by omega
  have h₁ := mapsTo_pow_of_ge hbm hN₁ hn₁
  have h₂ := mapsTo_pow_of_ge ham hN₂ hn₂
  refine ⟨n,by omega,W,hW,hdis,?_,?_⟩
  · intro x hx
    change (a^n*b^n) • x ∈ W
    rw [mul_smul]
    by_cases hxb : x ∈ identityLocus b
    · rw [pow_smul_of_fixed (smul_eq_of_mem_identityLocus hxb)]
      exact h₂ ⟨hx,hxb⟩
    · exact mapsTo_pow ham n (h₁ ⟨hx,hxb⟩)
  · intro x hx
    change (a^n*b^n) • x ∈ W
    rw [mul_smul]
    exact mapsTo_pow ham n (mapsTo_pow hbm n hx)

theorem zpow_smul_of_fixed {g : V} {x : Cantor} (hf : g • x = x) (n : ℤ) :
    g^n • x = x := by
  cases n with
  | ofNat n => simpa [zpow_natCast] using pow_smul_of_fixed hf n
  | negSucc n => simpa [zpow_negSucc] using inv_fixed (pow_smul_of_fixed hf (n+1))

/-- If the endpoint conjugate commutes with the pure element, the Z²
exclusion forces a common positive power and pointwise fixation of the active region. -/
theorem endpointKernel_fixes_of_commute {G : Subgroup V} (hZ : NoZ2 G)
    {a : G} (ha : Pure (a : V)) (hne : a ≠ 1)
    {h : G} (hh : h ∈ endpointKernel G a) (hc : Commute a (h*a*h⁻¹)) :
    h ∈ pointwiseFixer G (identityLocus (a : V))ᶜ := by
  let b := h*a*h⁻¹
  let d := a⁻¹*b
  have hca : Commute a d := (Commute.inv_right_self a).mul_right hc
  have hne' : (a : V) ≠ 1 := fun he => hne (Subtype.ext he)
  obtain ⟨⟨e,he⟩,_⟩ := ha.both_signs_of_ne_one hne'
  have hef := he.1
  have hpos := he.2
  obtain ⟨hbf,hbd⟩ := conj_fixed_displacement_of_endpointKernel hh (sinks_subset_activeFixed _ he)
  change (b : V) • e = e at hbf
  change displacement (b : V) e = displacement (a : V) e at hbd
  have hdf : (d : V) • e = e := by
    change ((a : V)⁻¹*(b : V)) • e = e
    rw [mul_smul,hbf,inv_fixed hef]
  have hdz : displacement (d : V) e = 0 := by
    change displacement ((a : V)⁻¹*(b : V)) e = 0
    rw [displacement_mul,hbf,displacement_inv_of_fixed hef,hbd]
    omega
  have hd : IsOfFinOrder d := by
    by_contra hn
    apply hZ
    apply embedsZ2_of_commuting_relation hca
    intro m n hr
    have hr' : (a : V)^m * (d : V)^n = 1 := congrArg Subtype.val hr
    have hj := congrArg (fun g : V => displacement g e) hr'
    rw [displacement_mul,zpow_smul_of_fixed hdf n,displacement_zpow_of_fixed hef,
      displacement_zpow_of_fixed hdf,hdz,mul_zero,add_zero,displacement_one] at hj
    have hm : m = 0 := (mul_eq_zero.mp hj).resolve_right (ne_of_gt hpos)
    have hdn : d^n = 1 := by simpa [hm] using hr
    exact ⟨hm,(zpow_eq_one_of_infinite_iff hn).mp hdn⟩
  obtain ⟨m,hm,hdm⟩ := isOfFinOrder_iff_pow_eq_one.mp hd
  have hpow : a^m = b^m := by
    have heq : a*d = b := by simp [d]
    rw [← heq,hca.mul_pow,hdm,mul_one]
  have hconj : b^m = h*a^m*h⁻¹ := by
    change (h*a*h⁻¹)^m = _
    exact conj_pow
  have hcomm : Commute h (a^m) := by
    have he := hpow.trans hconj
    have hf := congrArg (· * h) he
    simpa [mul_assoc,Commute,SemiconjBy,eq_comm] using hf
  have hcommV : Commute (h : V) ((a : V)^m) := hcomm.map G.subtype
  intro x hx
  by_cases hxs : x ∈ sources (a : V)
  · exact smul_eq_of_mem_identityLocus (mem_endpointKernel.mp hh (sources_subset_activeFixed _ hxs))
  · have ham := ha.pow hm
    have hx' : x ∉ identityLocus ((a : V)^m) := by
      rw [ha.identityLocus_pow hm]
      exact hx
    have hxs' : x ∉ sources ((a : V)^m) := by simpa only [ha.sources_pow hm] using hxs
    obtain ⟨q,hq,hlim⟩ := ham.forward_limit hx' hxs'
    have hq' : q ∈ sinks (a : V) := by simpa only [ha.sinks_pow hm] using hq
    have hqI := mem_endpointKernel.mp hh (sinks_subset_activeFixed _ hq')
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually ((isClopen_identityLocus _).isOpen.mem_nhds hqI))
    have hfix := smul_eq_of_mem_identityLocus (hN N le_rfl)
    apply MulAction.injective (((a : V)^m)^N)
    have he := (hcommV.pow_right N).eq
    change ((a : V)^m)^N • ((h : V) • x) = ((a : V)^m)^N • x
    rw [← mul_smul,← he,mul_smul]
    exact hfix

/-- Lemma 5.2, including both the derived-subgroup and clopen trapping
certificate and the prime-lamplighter conclusion. -/
theorem exact_endpointKernel {G : Subgroup V} (hZ : NoZ2 G)
    {a : G} (ha : Pure (a : V)) (hne : a ≠ 1) :
    endpointKernel G a = pointwiseFixer G (identityLocus (a : V))ᶜ ∨
      ∃ w t : G, (w : V) ∈ ⁅G,G⁆ ∧ w ≠ 1 ∧ ∃ W : Set Cantor, IsClopen W ∧
        Disjoint (ThompsonGroupV.clopenSupport (w : V)) W ∧
        MapsTo ((t : V) • ·) (ThompsonGroupV.clopenSupport (w : V)) W ∧
        MapsTo ((t : V) • ·) W W ∧ ∃ p : ℕ, p.Prime ∧ EmbedsIn (Lamplighter p) G := by
  classical
  by_cases h : ∀ h : G, h ∈ endpointKernel G a → Commute a (h*a*h⁻¹)
  · left
    exact le_antisymm (fun g hg => endpointKernel_fixes_of_commute hZ ha hne hg (h g hg))
      (pointwiseFixer_le_endpointKernel G a)
  · right
    push Not at h
    obtain ⟨g,hg,hcomm⟩ := h
    let b := g*a*g⁻¹
    let w := a⁻¹*b⁻¹*a*b
    have hw : w ≠ 1 := by
      intro he
      apply hcomm
      have hh : ⁅a⁻¹,b⁻¹⁆ = 1 := he
      exact (commutatorElement_eq_one_iff_commute.mp hh).inv_inv
    have hw' : (w : V) ∈ ⁅G,G⁆ :=
      Subgroup.commutator_mem_commutator (G.inv_mem a.property) (G.inv_mem b.property)
    obtain ⟨n,_,W,hW,hdis,hS,hT⟩ := endpoint_wandering_certificate ha hg
    let t := a^n*b^n
    let S := ThompsonGroupV.clopenSupport (w : V)
    have hl : SupportedIn w S := by
      intro x hx
      exact smul_eq_of_mem_identityLocus hx
    have hwand : ∀ i j : ℤ, i ≠ j → Disjoint (t^i • S) (t^j • S) :=
      wandering_of_trapping t hdis hS hT
    have hfin : IsOfFinOrder w := by
      by_contra hnf
      exact hZ (wandering_embedsZ2 hl hwand hnf)
    exact ⟨w,t,hw',hw,W,hW,hdis,hS,hT,wandering_embedsPrimeLamplighter hl hwand hw hfin⟩

theorem endpointKernel_eq_of_exclusions {G : Subgroup V} (hZ : NoZ2 G)
    (hL : NoPrimeLamplighter G) {a : G} (ha : Pure (a : V)) (hne : a ≠ 1) :
    endpointKernel G a = pointwiseFixer G (identityLocus (a : V))ᶜ := by
  rcases exact_endpointKernel hZ ha hne with he | ⟨w,t,_,_,W,_,_,_,_,p,hp,hemb⟩
  · exact he
  · exact False.elim (hL p hp hemb)


/-- The nonempty finite tuple promised by the trichotomy reduction. Its
kernel is finite because fixing the global active region makes the finite
restriction to the complementary neutral region injective. -/
theorem BoundedGeneration.exists_finite_jointKernel {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L)
    (hZ : NoZ2 G) (hW : NoPrimeLamplighter G) :
    ∃ P : Set Cantor, P.Finite ∧ P.Nonempty ∧
      Finite (jointKernel G (fun x : P => x.val)) := by
  classical
  obtain ⟨t,ht⟩ := h.finite_globalActive_cover hL
  let Q : Set Cantor := ⋃ a ∈ t, activeFixed a.val
  have hQ : Q.Finite := t.finite_toSet.biUnion fun a _ => activeFixed_finite _
  let P := insert (fun _ : ℕ => false) Q
  have hP : P.Finite := hQ.insert _
  have hnP : P.Nonempty := ⟨_,mem_insert _ _⟩
  let K := jointKernel G (fun x : P => x.val)
  have hfix (g : K) : ∀ x ∈ globalActive G, ((g : G) : V) • x = x := by
    intro x hx
    rw [ht] at hx
    obtain ⟨a,hat,hxa⟩ := mem_iUnion₂.mp hx
    let a' : G := ⟨a.val,a.property.1⟩
    have hg : (g : G) ∈ endpointKernel G a' := by
      apply mem_endpointKernel.mpr
      intro y hy
      have hyp : y ∈ P := mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨a,hat,hy⟩)
      exact mem_jointKernel.mp g.property ⟨y,hyp⟩
    rw [endpointKernel_eq_of_exclusions hZ hW a.property.2.1 (fun he => a.property.2.2 (congrArg Subtype.val he))] at hg
    exact hg x hxa
  let R := (neutralRestriction G).range
  let _ : Finite R := h.finite_neutralRestriction_range hL
  let f : K → R := fun g => ⟨neutralRestriction G g,⟨g,rfl⟩⟩
  have hf : Function.Injective f := by
    intro g g' he
    apply Subtype.ext
    apply Subtype.ext
    apply FaithfulSMul.eq_of_smul_eq_smul (α := Cantor)
    intro x
    by_cases hx : x ∈ globalNeutral G
    · have he' : neutralRestriction G g = neutralRestriction G g' := congrArg Subtype.val he
      exact congrArg (fun e : Equiv.Perm (globalNeutral G) => (e ⟨x,hx⟩ : Cantor)) he'
    · exact (hfix g x hx).trans (hfix g' x hx).symm
  exact ⟨P,hP,hnP,Finite.of_injective f hf⟩


/-- Reindex the finite endpoint set by a literal nonempty tuple, for the
minimal-tuple argument of the subsequent phase. -/
theorem BoundedGeneration.exists_nonempty_finiteTuple {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L)
    (hZ : NoZ2 G) (hW : NoPrimeLamplighter G) :
    ∃ n : ℕ, 0 < n ∧ ∃ T : Fin n → Cantor, Finite (jointKernel G T) := by
  classical
  obtain ⟨P,hP,hne,hK⟩ := h.exists_finite_jointKernel hL hZ hW
  let _ : Fintype P := hP.fintype
  let _ : Nonempty P := hne.to_subtype
  let n := Fintype.card P
  let e : Fin n ≃ P := (Fintype.equivFin P).symm
  let T : Fin n → Cantor := fun i => (e i).val
  have he : jointKernel G T = jointKernel G (fun x : P => x.val) := by
    ext g
    simp only [mem_jointKernel,T]
    constructor
    · intro hg x
      obtain ⟨i,rfl⟩ := e.surjective x
      exact hg i
    · exact fun hg i => hg (e i)
  exact ⟨n,Fintype.card_pos,T,he.symm ▸ hK⟩

end Trichotomy
