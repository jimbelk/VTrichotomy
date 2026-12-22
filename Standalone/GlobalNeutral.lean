import NeutralHeight

/-! # The uniform globally neutral region (Theorem 3.1)

X₀ is the intersection of the ambient identity-germ loci of every pure
element in G. The complementary region is denoted globalActive.
-/
namespace Trichotomy
open Set
open scoped Pointwise

/-- All rays at which every pure element of G has identity germ. -/
def globalNeutral (G : Subgroup V) : Set Cantor :=
  ⋂ g : {g : V // g ∈ G ∧ Pure g}, identityLocus g.val

def globalActive (G : Subgroup V) : Set Cantor := (globalNeutral G)ᶜ

@[simp] theorem mem_globalNeutral {G : Subgroup V} {x : Cantor} :
    x ∈ globalNeutral G ↔ ∀ g : V, g ∈ G → Pure g → x ∈ identityLocus g := by
  constructor
  · intro hx g hg hp
    exact Set.mem_iInter.mp hx ⟨g,hg,hp⟩
  · intro hx
    exact Set.mem_iInter.mpr (fun g => hx g.val g.property.1 g.property.2)

theorem isClosed_globalNeutral (G : Subgroup V) : IsClosed (globalNeutral G) :=
  isClosed_iInter (fun g => (isClopen_identityLocus g.val).isClosed)

/-- The globally neutral region is invariant under every element of G. -/
theorem globalNeutral_smul_mem {G : Subgroup V} {g : V} (hg : g ∈ G) {x : Cantor}
    (hx : x ∈ globalNeutral G) : g • x ∈ globalNeutral G := by
  rw [mem_globalNeutral] at hx ⊢
  intro a ha hp
  let b := g⁻¹ * a * g
  have hb : b ∈ G := G.mul_mem (G.mul_mem (G.inv_mem hg) ha) hg
  have hbp : Pure b := by simpa only [inv_inv] using hp.conj g⁻¹
  have hxb := hx b hb hbp
  have he : g*b*g⁻¹ = a := by dsimp [b]; group
  rw [← he,identityLocus_conj,Set.mem_smul_set_iff_inv_smul_mem,inv_smul_smul]
  exact hxb

theorem globalNeutral_smul_iff {G : Subgroup V} {g : V} (hg : g ∈ G) {x : Cantor} :
    g • x ∈ globalNeutral G ↔ x ∈ globalNeutral G := by
  constructor
  · intro hx
    simpa only [inv_smul_smul] using globalNeutral_smul_mem (G.inv_mem hg) hx
  · exact globalNeutral_smul_mem hg

theorem globalNeutral_smul_eq {G : Subgroup V} {g : V} (hg : g ∈ G) :
    g • globalNeutral G = globalNeutral G := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, globalNeutral_smul_iff (G.inv_mem hg)]

theorem globalActive_smul_iff {G : Subgroup V} {g : V} (hg : g ∈ G) {x : Cantor} :
    g • x ∈ globalActive G ↔ x ∈ globalActive G := by
  simp only [globalActive,Set.mem_compl_iff,globalNeutral_smul_iff hg]

theorem globalActive_smul_eq {G : Subgroup V} {g : V} (hg : g ∈ G) :
    g • globalActive G = globalActive G := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem,globalActive_smul_iff (G.inv_mem hg)]

/-- A strict self-extension in G is impossible on any cylinder containing a
globally neutral point: its positive pure power has nonzero displacement there. -/
theorem Branch.not_mem_globalNeutral_of_extension {G : Subgroup V} {g : V}
    (hg : g ∈ G) {u v : Word} (h : Branch g u (u++v)) (hv : v ≠ [])
    {x : Cantor} (hx : x ∈ PiNat.wordCylinder u) : x ∉ globalNeutral G := by
  intro hX
  obtain ⟨n,hn,hp⟩ := exists_pure_power g
  have hN := mem_globalNeutral.mp hX (g^n) (G.pow_mem hg n) hp
  have hz := displacement_eq_zero_of_mem_identityLocus hN
  rw [(h.iterate_extension n).displacement_eq hx,branchChange] at hz
  have hlen : (List.replicate n v).flatten.length = n * v.length := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ,Nat.succ_mul,Nat.add_comm]
  have hl : 0 < n*v.length := Nat.mul_pos hn (List.length_pos_iff.mpr hv)
  simp only [List.length_append,hlen,Nat.cast_add] at hz
  omega

/-- Precisely the constants of Theorem 3.1. -/
def neutralB (L : ℕ) : ℕ := L*2^L

def neutralD (L : ℕ) : ℕ := neutralB L + L

/-- The upper displacement bound on X₀, using exactly 2^L+1 thresholds. -/
theorem BoundedGeneration.globalNeutral_upper {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L)
    {x : Cantor} (hx : x ∈ globalNeutral G) {g : V} (hg : g ∈ G) :
    displacement g x ≤ (neutralB L : ℤ) := by
  by_contra! hbig
  obtain ⟨n,p,hp,hpn⟩ := h.exists_path hg
  have hstep : ∀ i < n, pathHeight p x (i+1) ≤ pathHeight p x i + L := by
    intro i hi
    have := (hp.height_step x hi).2
    omega
  have hn : (L : ℤ)*(2^L : ℕ) < pathHeight p x n := by
    simpa only [neutralB,Nat.cast_mul,pathHeight,hpn] using hbig
  obtain ⟨r,hr,hmono,hlt,hlast⟩ := threshold_records (pathHeight p x)
    hL (hp.height_zero x) hstep hn
  obtain ⟨a,b,hab,he⟩ := pigeonhole_prefix L (fun k => p (r k) • x)
  have hij := hmono hab
  obtain ⟨v,hv,hbr⟩ := hp.strict_return x hij (hr b).le he
    (by intro k hk hkj; rcases eq_or_lt_of_le hk with heq | hlt'
        · rw [← heq]
        · exact (hlast a k hlt' (by have := hr b; omega)).le)
    (hlt a b hab)
  have hbmem := G.mul_mem (hp.2.1 (r b) (hr b).le) (G.inv_mem (hp.2.1 (r a) (hr a).le))
  exact hbr.not_mem_globalNeutral_of_extension hbmem hv (mem_prefix _ _)
    (globalNeutral_smul_mem (hp.2.1 (r a) (hr a).le) hx)

/-- Both sides of the claimed bound, with no unspecified constants. -/
theorem BoundedGeneration.globalNeutral_bounds {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L)
    {x : Cantor} (hx : x ∈ globalNeutral G) {g : V} (hg : g ∈ G) :
    -(neutralB L : ℤ) ≤ displacement g x ∧ displacement g x ≤ (neutralB L : ℤ) := by
  have hu := h.globalNeutral_upper hL hx hg
  have hi := h.globalNeutral_upper hL (globalNeutral_smul_mem hg hx) (G.inv_mem hg)
  rw [displacement_inv_image] at hi
  exact ⟨by omega,hu⟩

theorem BoundedGeneration.globalNeutral_abs_bound {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L)
    {x : Cantor} (hx : x ∈ globalNeutral G) {g : V} (hg : g ∈ G) :
    |displacement g x| ≤ (neutralB L : ℤ) :=
  abs_le.mpr (h.globalNeutral_bounds hL hx hg)

/-- Every element of G acts on the entire depth-D cylinder of a neutral ray by
one prefix substitution, with target length at most D+B. -/
theorem BoundedGeneration.neutralBranch {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L)
    {x : Cantor} (hx : x ∈ globalNeutral G) {g : V} (hg : g ∈ G) :
    ∃ v : Word, Branch g (initialWord x (neutralD L)) v ∧
      v.length ≤ neutralD L + neutralB L := by
  obtain ⟨n,p,hp,hpn⟩ := h.exists_path hg
  have h0 := hp.height_zero x
  have hmin : ∀ j < n, (L : ℤ) ≤ ((initialWord x (neutralD L)).length : ℤ) +
      pathHeight p x (0+j) - pathHeight p x 0 := by
    intro j hj
    have hl := (h.globalNeutral_bounds hL hx (hp.2.1 j hj.le)).1
    simp only [prefix_length,zero_add,h0,sub_zero,neutralD,Nat.cast_add]
    change -(neutralB L : ℤ) ≤ pathHeight p x j at hl
    omega
  have hxu : p 0 • x ∈ PiNat.wordCylinder (initialWord x (neutralD L)) := by
    simpa only [hp.1,one_smul] using mem_prefix x (neutralD L)
  obtain ⟨v,hv,hlen⟩ := hp.segment x 0 n (by simp) hxu hmin
  simp only [zero_add,hpn,hp.1,inv_one,mul_one] at hv
  refine ⟨v,hv,?_⟩
  rw [prefix_length,zero_add,h0,sub_zero] at hlen
  rw [pathHeight,hpn] at hlen
  have hu := (h.globalNeutral_bounds hL hx hg).2
  omega

/-- All points of a depth-D cylinder through a neutral point have finite
G-orbits: the orbit lies in the finite image of the set of bounded-length words. -/
theorem BoundedGeneration.finite_orbit_on_neutralCylinder {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L) {x : Cantor} (hx : x ∈ globalNeutral G)
    {y : Cantor} (hy : y ∈ PiNat.wordCylinder (initialWord x (neutralD L))) :
    (Set.range fun g : G => (g : V) • y).Finite := by
  obtain ⟨ξ,hξ⟩ := hy
  have hF := (finite_words_le (neutralD L + neutralB L)).image (fun v => PiNat.prependWord v ξ)
  apply hF.subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨v,hv,hlen⟩ := h.neutralBranch hL hx g.property
  refine ⟨v,hlen,?_⟩
  change PiNat.prependWord v ξ = (g : V) • y
  rw [← hξ,hv ξ]

/-- Every pure element fixes a point having a finite G-orbit, when it belongs to G. -/
theorem Pure.fixed_of_finite_group_orbit {G : Subgroup V} {a : V} (ha : a ∈ G)
    (hp : Pure a) {y : Cantor} (hf : (Set.range fun g : G => (g : V) • y).Finite) :
    a • y = y := by
  let F : Set Cantor := Set.range fun g : G => (g : V) • y
  let _ : Finite F := hf.to_subtype
  let f : ℕ → F := fun n => ⟨a^n • y,⟨⟨a^n,G.pow_mem ha n⟩,rfl⟩⟩
  have hn := not_injective_infinite_finite f
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨m,n,he,hne⟩ := hn
  have he' : a^m • y = a^n • y := congrArg Subtype.val he
  have hper (s t : ℕ) (hst : s < t) (hst' : a^s • y = a^t • y) :
      a • y = y := by
    apply hp y (t-s) (by omega)
    apply MulAction.injective (a^s)
    change a^s • (a^(t-s) • y) = a^s • y
    rw [← mul_smul,← pow_add,Nat.add_sub_of_le hst.le]
    exact hst'.symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hper m n hlt he'
  · exact hper n m hgt he'.symm

/-- The entire depth-D cylinder about any neutral ray is neutral. -/
theorem BoundedGeneration.neutralCylinder_subset {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L) {x : Cantor} (hx : x ∈ globalNeutral G) :
    PiNat.wordCylinder (initialWord x (neutralD L)) ⊆ globalNeutral G := by
  intro y hy
  rw [mem_globalNeutral]
  intro a ha hp
  apply (mem_identityLocus_iff_fixes_cylinder a y).mpr
  exact ⟨initialWord x (neutralD L),hy,fun z hz =>
    hp.fixed_of_finite_group_orbit ha (h.finite_orbit_on_neutralCylinder hL hx hz)⟩

/-- All words of depth D whose cylinders lie inside the globally neutral region. -/
def neutralWords (G : Subgroup V) (D : ℕ) : Set Word :=
  {u | u.length = D ∧ PiNat.wordCylinder u ⊆ globalNeutral G}

theorem finite_neutralWords (G : Subgroup V) (D : ℕ) : (neutralWords G D).Finite :=
  (finite_words_le D).subset fun _ hu => hu.1.le

theorem BoundedGeneration.neutralWord_mem {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L) {x : Cantor} (hx : x ∈ globalNeutral G) :
    initialWord x (neutralD L) ∈ neutralWords G (neutralD L) :=
  ⟨prefix_length _ _,h.neutralCylinder_subset hL hx⟩

/-- The required finite depth-D cylinder decomposition. -/
theorem BoundedGeneration.globalNeutral_eq_cylinders {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L) :
    globalNeutral G = ⋃ u ∈ neutralWords G (neutralD L), PiNat.wordCylinder u := by
  ext x
  constructor
  · intro hx
    exact Set.mem_biUnion (h.neutralWord_mem hL hx) (mem_prefix x (neutralD L))
  · intro hx
    obtain ⟨u,hu,hxu⟩ := Set.mem_iUnion₂.mp hx
    exact hu.2 hxu

theorem BoundedGeneration.isClopen_globalNeutral {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L) : IsClopen (globalNeutral G) := by
  refine ⟨isClosed_globalNeutral G,?_⟩
  rw [h.globalNeutral_eq_cylinders hL]
  exact isOpen_biUnion (fun u _ => (PiNat.isClopen_wordCylinder u).isOpen)

theorem BoundedGeneration.isClopen_globalActive {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L) : IsClopen (globalActive G) :=
  (h.isClopen_globalNeutral hL).compl

end Trichotomy
