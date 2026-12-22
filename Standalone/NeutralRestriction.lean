import GlobalNeutral

/-! # Finite restriction image and compact active cover

This completes the proof of Theorem 3.1, with a genuine permutation
representation on the invariant neutral set and explicit finite code spaces.
-/
namespace Trichotomy
open Set
open scoped Pointwise

/-- An initial word agrees with every word of that length containing the ray. -/
theorem initialWord_eq_of_mem {u : Word} {x : Cantor}
    (hx : x ∈ PiNat.wordCylinder u) : initialWord x u.length = u := by
  rcases PiNat.prefix_or_prefix_of_mem_wordCylinder (mem_prefix x u.length) hx with h | h
  · exact h.eq_of_length_le (by simp)
  · exact (h.eq_of_length_le (by simp)).symm

/-- The neutral restriction bound holds on every cylinder in the decomposition,
independently of a choice of its neutral ray. -/
theorem BoundedGeneration.neutralBranch_word {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L)
    {u : Word} (hu : u ∈ neutralWords G (neutralD L)) {g : V} (hg : g ∈ G) :
    ∃ v : Word, Branch g u v ∧ v.length ≤ neutralD L + neutralB L := by
  obtain ⟨x,hx⟩ := PiNat.wordCylinder_nonempty u
  obtain ⟨v,hv,hlen⟩ := h.neutralBranch hL (hu.2 hx) hg
  have he := initialWord_eq_of_mem hx
  rw [hu.1] at he
  rw [he] at hv
  exact ⟨v,hv,hlen⟩

/-- The restriction representation of G on its globally neutral region,
as a group homomorphism to actual permutations (no finite-image assumption). -/
def neutralRestriction (G : Subgroup V) : G →* Equiv.Perm (globalNeutral G) where
  toFun g :=
    { toFun := fun x => ⟨(g : V) • x.val, globalNeutral_smul_mem g.property x.property⟩
      invFun := fun x => ⟨(g : V)⁻¹ • x.val,globalNeutral_smul_mem (G.inv_mem g.property) x.property⟩
      left_inv := fun x => Subtype.ext (inv_smul_smul (g : V) x.val)
      right_inv := fun x => Subtype.ext (smul_inv_smul (g : V) x.val) }
  map_one' := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change (1 : V) • x.val = x.val
    exact one_smul _ _
  map_mul' := by
    intro g h
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change ((g : V) * (h : V)) • x.val = (g : V) • ((h : V) • x.val)
    exact mul_smul _ _ _

@[simp] theorem neutralRestriction_apply {G : Subgroup V} (g : G) (x : globalNeutral G) :
    (neutralRestriction G g x : Cantor) = (g : V) • x.val := rfl

theorem mem_neutralRestriction_ker {G : Subgroup V} (g : G) :
    g ∈ (neutralRestriction G).ker ↔ ∀ x ∈ globalNeutral G, (g : V) • x = x := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg x hx
    have he := congrArg (fun e : Equiv.Perm (globalNeutral G) => (e ⟨x,hx⟩ : Cantor)) hg
    exact he
  · intro h
    apply Equiv.ext
    intro x
    exact Subtype.ext (h x.val x.property)

/-- The restriction image of G on X₀ is finite: the code of g is its tuple of
bounded-length target words, indexed by the finitely many neutral depth-D
cylinders. Equal codes force equal permutations on the entire X₀. -/
theorem BoundedGeneration.finite_neutralRestriction {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L) :
    (Set.range (neutralRestriction G)).Finite := by
  classical
  let W := neutralWords G (neutralD L)
  let Z : Set Word := {v | v.length ≤ neutralD L + neutralB L}
  let _ : Finite W := (finite_neutralWords G (neutralD L)).to_subtype
  let _ : Finite Z := (finite_words_le (neutralD L + neutralB L)).to_subtype
  have hbranch : ∀ g : G, ∀ u : W, ∃ v : Word,
      Branch (g : V) u.val v ∧ v ∈ Z :=
    fun g u => h.neutralBranch_word hL u.property g.property
  choose v hv hvlen using hbranch
  let code : G → (W → Z) := fun g u => ⟨v g u,hvlen g u⟩
  have hcode : ∀ g g' : G, code g = code g' → neutralRestriction G g = neutralRestriction G g' := by
    intro g g' he
    apply Equiv.ext
    intro x
    apply Subtype.ext
    let u : W := ⟨initialWord x.val (neutralD L),h.neutralWord_mem hL x.property⟩
    have he' : v g u = v g' u := congrArg Subtype.val (congrFun he u)
    obtain ⟨ξ,hξ⟩ := mem_prefix x.val (neutralD L)
    change (g : V) • x.val = (g' : V) • x.val
    rw [← hξ]
    change (g : V) • PiNat.prependWord u.val ξ = (g' : V) • PiNat.prependWord u.val ξ
    rw [hv g u ξ,hv g' u ξ,he']
  let T := Set.range (neutralRestriction G)
  have hT : ∀ t : T, ∃ g : G, neutralRestriction G g = t.val := fun t => t.property
  choose rep hrep using hT
  have hi : Function.Injective (fun t : T => code (rep t)) := by
    intro t t' he
    apply Subtype.ext
    rw [← hrep t,← hrep t']
    exact hcode _ _ he
  let _ : Finite T := Finite.of_injective _ hi
  exact Set.toFinite _

/-- Finite image as the range subgroup, for the later finite-index arguments. -/
theorem BoundedGeneration.finite_neutralRestriction_range {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L) :
    Finite (neutralRestriction G).range :=
  (h.finite_neutralRestriction hL).to_subtype

/-- Nonidentity pure elements of a subgroup, as a convenient index type. -/
def NontrivialPure (G : Subgroup V) := {g : V // g ∈ G ∧ Pure g ∧ g ≠ 1}

/-- The complement of X₀ is the union of active regions of nonidentity pure elements. -/
theorem globalActive_eq_union (G : Subgroup V) :
    globalActive G = ⋃ a : NontrivialPure G, (identityLocus a.val)ᶜ := by
  ext x
  simp only [globalActive,Set.mem_compl_iff,mem_globalNeutral,Set.mem_iUnion]
  constructor
  · intro hx
    push Not at hx
    obtain ⟨g,hg,hp,hn⟩ := hx
    have hne : g ≠ 1 := by
      intro he
      subst g
      simp [identityLocus] at hn
    exact ⟨⟨g,hg,hp,hne⟩,hn⟩
  · rintro ⟨a,ha⟩ hx
    exact ha (hx a.val a.property.1 a.property.2.1)

/-- Compactness gives a finite union of active regions of nonidentity pure elements.
The empty union is allowed exactly when the global active region is empty. -/
theorem BoundedGeneration.finite_globalActive_cover {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L) :
    ∃ t : Finset (NontrivialPure G),
      globalActive G = ⋃ a ∈ t, (identityLocus a.val)ᶜ := by
  classical
  have hc : IsCompact (globalActive G) := (h.isClopen_globalActive hL).isClosed.isCompact
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover
    (fun a : NontrivialPure G => (identityLocus a.val)ᶜ)
    (fun a => (isClopen_identityLocus a.val).isClosed.isOpen_compl)
    (globalActive_eq_union G).subset
  refine ⟨t,Subset.antisymm ht ?_⟩
  intro x hx
  obtain ⟨a,ha,hxa⟩ := Set.mem_iUnion₂.mp hx
  rw [globalActive_eq_union]
  exact Set.mem_iUnion.mpr ⟨a,hxa⟩

theorem BoundedGeneration.nonempty_globalActive_cover {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L) (hU : (globalActive G).Nonempty) :
    ∃ t : Finset (NontrivialPure G), t.Nonempty ∧
      globalActive G = ⋃ a ∈ t, (identityLocus a.val)ᶜ := by
  obtain ⟨t,ht⟩ := h.finite_globalActive_cover hL
  obtain ⟨x,hx⟩ := hU
  rw [ht] at hx
  obtain ⟨a,ha,_⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨t,⟨a,ha⟩,ht⟩

/-- If every point is globally neutral, faithfulness of the ambient action and
finiteness of the restriction image imply finiteness of the subgroup. -/
theorem BoundedGeneration.finite_of_globalNeutral_univ {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L) (hX : globalNeutral G = univ) : Finite G := by
  let T := Set.range (neutralRestriction G)
  let _ : Finite T := (h.finite_neutralRestriction hL).to_subtype
  let f : G → T := fun g => ⟨neutralRestriction G g,⟨g,rfl⟩⟩
  apply Finite.of_injective f
  intro g g' he
  apply Subtype.ext
  apply FaithfulSMul.eq_of_smul_eq_smul (α := Cantor)
  intro x
  have hx : x ∈ globalNeutral G := by rw [hX]; exact Set.mem_univ _
  have he' : neutralRestriction G g = neutralRestriction G g' := congrArg Subtype.val he
  have he'' := congrArg (fun e : Equiv.Perm (globalNeutral G) => (e ⟨x,hx⟩ : Cantor)) he'
  exact he''

theorem BoundedGeneration.finite_of_globalActive_empty {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L) (hU : globalActive G = ∅) : Finite G :=
  h.finite_of_globalNeutral_univ hL (by
    ext x
    simp only [Set.mem_univ,iff_true]
    by_contra hx
    have he : x ∈ globalActive G := hx
    rw [hU] at he
    exact he)

/-- The precise package of conclusions of Theorem 3.1, at the explicit constants
B₀=L·2^L and D=B₀+L. -/
structure UniformNeutralRegion (G : Subgroup V) (L : ℕ) : Prop where
  displacement_bound : ∀ x ∈ globalNeutral G, ∀ g ∈ G, |displacement g x| ≤ (neutralB L : ℤ)
  cylinder_decomposition :
    globalNeutral G = ⋃ u ∈ neutralWords G (neutralD L), PiNat.wordCylinder u
  finite_cylinder_words : (neutralWords G (neutralD L)).Finite
  restriction_finite : (Set.range (neutralRestriction G)).Finite
  neutral_clopen : IsClopen (globalNeutral G)
  active_clopen : IsClopen (globalActive G)
  finite_active_cover : ∃ t : Finset (NontrivialPure G),
    globalActive G = ⋃ a ∈ t, (identityLocus a.val)ᶜ
  finite_if_active_empty : globalActive G = ∅ → Finite G

/-- Theorem 3.1, for any subgroup and positive bound L on a generating set. -/
theorem BoundedGeneration.uniform_neutral_region {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L) : UniformNeutralRegion G L :=
  ⟨fun _ hx _ hg => h.globalNeutral_abs_bound hL hx hg,
    h.globalNeutral_eq_cylinders hL,finite_neutralWords G (neutralD L),
    h.finite_neutralRestriction hL,h.isClopen_globalNeutral hL,h.isClopen_globalActive hL,
    h.finite_globalActive_cover hL,h.finite_of_globalActive_empty hL⟩

/-- Literal formulation with the manuscript's specified generators and bound. -/
theorem uniform_neutral_region {G : Subgroup V} {L : ℕ} {S : Set V}
    (hS : Subgroup.closure S = G) (hL : 0 < L) (hdepth : ∀ g ∈ S, TableBound g L) :
    UniformNeutralRegion G L :=
  (BoundedGeneration.of_generators hS hdepth).uniform_neutral_region hL

/-- Theorem 3.1 starting with the specified source and target trees of
the generators' tables. Thus the literal common leaf-depth hypothesis of
the manuscript implies all of the certified conclusions at the same L. -/
theorem uniform_neutral_region_of_tables {G : Subgroup V} {L : ℕ} {S : Set V}
    (hS : Subgroup.closure S = G) (hL : 0 < L)
    (hdepth : ∀ g ∈ S, ∃ (D R : BinaryTree Unit) (σ : Fin D.numLeaves ≃ Fin R.numLeaves),
      g = ThompsonGroupV.mkTreePair D R σ ∧
        (∀ i, (D.leafAddr i).length ≤ L) ∧ (∀ i, (R.leafAddr i).length ≤ L)) :
    UniformNeutralRegion G L := by
  apply uniform_neutral_region hS hL
  intro g hg
  obtain ⟨D,R,σ,rfl,hd,hr⟩ := hdepth g hg
  exact tableBound_of_treePair D R σ hd hr

/-- In particular, every finitely generated subgroup of V satisfies Theorem 3.1. -/
theorem uniform_neutral_region_of_fg {G : Subgroup V} (hG : G.FG) :
    ∃ L : ℕ, 0 < L ∧ BoundedGeneration G L ∧ UniformNeutralRegion G L := by
  obtain ⟨L,hL,h⟩ := exists_boundedGeneration hG
  exact ⟨L,hL,h,h.uniform_neutral_region hL⟩

end Trichotomy
