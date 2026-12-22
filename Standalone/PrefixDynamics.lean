import PaperLib.GroupTheory.Thompson.Support

/-! # Ambient prefix dynamics for the trichotomy of subgroups of V

Private research module, based on the binary PaperLib model. We use left actions.
A branch is a substitution valid on its *entire* ambient cylinder. -/

namespace Trichotomy

open Set
open scoped Pointwise

abbrev Cantor := ℕ → Bool
abbrev V := ThompsonGroupV
abbrev Word := List Bool

/-- The prefix substitution `u ξ ↦ v ξ` is a branch of `g`. -/
def Branch (g : V) (u v : Word) : Prop :=
  ∀ ξ : Cantor, g • PiNat.prependWord u ξ = PiNat.prependWord v ξ

/-- A branch can be restricted by appending the same word on both sides. -/
theorem Branch.refine {g : V} {u v : Word} (h : Branch g u v) (w : Word) :
    Branch g (u ++ w) (v ++ w) := by
  intro ξ
  simpa only [PiNat.prependWord_append] using h (PiNat.prependWord w ξ)

/-- The image of the whole cylinder of a branch is its target cylinder. -/
theorem Branch.image {g : V} {u v : Word} (h : Branch g u v) :
    (fun x : Cantor => g • x) '' PiNat.wordCylinder u = PiNat.wordCylinder v := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, ⟨ξ, rfl⟩, rfl⟩
    change g • PiNat.prependWord u ξ ∈ PiNat.wordCylinder v
    rw [h ξ]
    exact PiNat.prependWord_mem_wordCylinder v ξ
  · rintro y ⟨ξ, rfl⟩
    exact ⟨PiNat.prependWord u ξ, PiNat.prependWord_mem_wordCylinder u ξ, h ξ⟩

/-- The source and target words of a substitution determine an integer displacement. -/
def branchChange (u v : Word) : ℤ := (v.length : ℤ) - (u.length : ℤ)

@[simp] theorem branchChange_refine (u v w : Word) :
    branchChange (u ++ w) (v ++ w) = branchChange u v := by
  simp [branchChange, List.length_append]

/-- A cylinder determines its finite address uniquely. -/
theorem wordCylinder_injective : Function.Injective (PiNat.wordCylinder (α := Bool)) := by
  intro u v huv
  exact (PiNat.wordCylinder_subset_wordCylinder_iff.mp huv.symm.subset).eq_of_length_le
    (PiNat.wordCylinder_subset_wordCylinder_iff.mp huv.subset).length_le

/-- On the same source cylinder, branches cannot have different target words. -/
theorem Branch.target_eq {g : V} {u v v' : Word} (h : Branch g u v)
    (h' : Branch g u v') : v = v' :=
  wordCylinder_injective (h.image.symm.trans h'.image)

/-- The displacement is intrinsic even when branch source words differ. -/
theorem Branch.change_eq_of_mem {g : V} {u v u' v' : Word} {x : Cantor}
    (h : Branch g u v) (h' : Branch g u' v')
    (hx : x ∈ PiNat.wordCylinder u) (hx' : x ∈ PiNat.wordCylinder u') :
    branchChange u v = branchChange u' v' := by
  rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hx hx' with hpre | hpre
  · obtain ⟨w, rfl⟩ := hpre
    rw [← branchChange_refine u v w, (h.refine w).target_eq h']
  · obtain ⟨w, rfl⟩ := hpre
    rw [← branchChange_refine u' v' w, (h'.refine w).target_eq h]

/-- A branch exists about every ray, using any tree-pair description. -/
theorem exists_branch (g : V) (x : Cantor) :
    ∃ u v : Word, Branch g u v ∧ x ∈ PiNat.wordCylinder u := by
  obtain ⟨D, R, σ, rfl⟩ := ThompsonGroupV.exists_mkTreePair g
  let i := D.leafIdx x
  exact ⟨D.leafAddr i, R.leafAddr (σ i),
    ThompsonGroupV.mkTreePair_smul_prependWord D R σ i,
    D.mem_wordCylinder_leafAddr_leafIdx x⟩

/-- The local length change `λₓ(g)`: target length minus source length. -/
noncomputable def displacement (g : V) (x : Cantor) : ℤ :=
  branchChange (exists_branch g x).choose (exists_branch g x).choose_spec.choose

/-- The displacement computed from any entire branch containing the ray. -/
theorem Branch.displacement_eq {g : V} {u v : Word} {x : Cantor} (h : Branch g u v)
    (hx : x ∈ PiNat.wordCylinder u) : displacement g x = branchChange u v := by
  unfold displacement
  exact (exists_branch g x).choose_spec.choose_spec.1.change_eq_of_mem h
    (exists_branch g x).choose_spec.choose_spec.2 hx

/-- The identity substitution on any source cylinder. -/
theorem branch_one (u : Word) : Branch (1 : V) u u := by
  intro ξ; simp

/-- Inversion reverses a branch. -/
theorem Branch.inv {g : V} {u v : Word} (h : Branch g u v) : Branch g⁻¹ v u := by
  intro ξ
  rw [← h ξ, inv_smul_smul]

/-- Composition of matching branches, in the left action convention. -/
theorem Branch.comp {g h : V} {u v w : Word} (hg : Branch g v w)
    (hh : Branch h u v) : Branch (g * h) u w := by
  intro ξ; rw [mul_smul, hh ξ, hg ξ]

/-- Branch source membership gives target membership under the action. -/
theorem Branch.smul_mem {g : V} {u v : Word} {x : Cantor} (h : Branch g u v)
    (hx : x ∈ PiNat.wordCylinder u) : g • x ∈ PiNat.wordCylinder v := by
  rw [← h.image]
  exact ⟨x, hx, rfl⟩

/-- An image lying in a refined target cylinder comes from the matching refined source. -/
theorem Branch.mem_refine_of_smul_mem {g : V} {u v w : Word} {x : Cantor}
    (h : Branch g u v) (hx : x ∈ PiNat.wordCylinder u)
    (hy : g • x ∈ PiNat.wordCylinder (v ++ w)) :
    x ∈ PiNat.wordCylinder (u ++ w) := by
  obtain ⟨ξ, rfl⟩ := hx
  obtain ⟨η, hη⟩ := hy
  have heq : PiNat.prependWord v (PiNat.prependWord w η) = PiNat.prependWord v ξ := by
    rw [← PiNat.prependWord_append, hη, h ξ]
  have htail := PiNat.prependWord_injective v heq
  rw [← htail, ← PiNat.prependWord_append]
  exact PiNat.prependWord_mem_wordCylinder (u ++ w) η

@[simp] theorem displacement_one (x : Cantor) : displacement 1 x = 0 := by
  rw [(branch_one []).displacement_eq (by simp)]
  rfl

/-- The cocycle formula of the manuscript, with the left action. -/
theorem displacement_mul (g h : V) (x : Cantor) :
    displacement (g * h) x = displacement g (h • x) + displacement h x := by
  obtain ⟨u, v, hh, hx⟩ := exists_branch h x
  obtain ⟨a, b, hg, hy⟩ := exists_branch g (h • x)
  have hv := hh.smul_mem hx
  rw [hg.displacement_eq hy, hh.displacement_eq hx]
  rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hv hy with hpre | hpre
  · obtain ⟨w, rfl⟩ := hpre
    have hx' := hh.mem_refine_of_smul_mem hx hy
    rw [(hg.comp (hh.refine w)).displacement_eq hx']
    simp [branchChange, List.length_append]
    omega
  · obtain ⟨w, rfl⟩ := hpre
    rw [((hg.refine w).comp hh).displacement_eq hx]
    simp [branchChange, List.length_append]
    omega

/-- The inverse cocycle rule at the image ray. -/
theorem displacement_inv_image (g : V) (x : Cantor) :
    displacement g⁻¹ (g • x) = - displacement g x := by
  have h := displacement_mul g⁻¹ g x
  rw [inv_mul_cancel, displacement_one] at h
  omega

/-- The neutral/identity locus, defined by the already verified ambient clopen support. -/
def identityLocus (g : V) : Set Cantor := (ThompsonGroupV.clopenSupport g)ᶜ

theorem isClopen_identityLocus (g : V) : IsClopen (identityLocus g) :=
  (ThompsonGroupV.isClopen_clopenSupport g).compl

/-- A point in a branch with equal source and target has an identity germ. -/
theorem Branch.mem_identityLocus {g : V} {u : Word} {x : Cantor} (h : Branch g u u)
    (hx : x ∈ PiNat.wordCylinder u) : x ∈ identityLocus g := by
  have hsub : ThompsonGroupV.movedSet g ⊆ (PiNat.wordCylinder u)ᶜ := by
    rintro y hy ⟨ξ, rfl⟩
    exact hy (h ξ)
  have hcl := closure_minimal hsub (PiNat.isOpen_wordCylinder u).isClosed_compl
  exact fun hmem => hcl hmem hx

/-- Exactly the ambient identity branches comprise the identity locus. -/
theorem mem_identityLocus_iff_branch (g : V) (x : Cantor) :
    x ∈ identityLocus g ↔ ∃ u : Word, Branch g u u ∧ x ∈ PiNat.wordCylinder u := by
  constructor
  · intro hx
    obtain ⟨D, R, σ, rfl⟩ := ThompsonGroupV.exists_mkTreePair g
    let i := D.leafIdx x
    have hmem := D.mem_wordCylinder_leafAddr_leafIdx x
    have heq : R.leafAddr (σ i) = D.leafAddr i := by
      by_contra hne
      apply hx
      rw [ThompsonGroupV.clopenSupport_mkTreePair]
      exact Set.mem_biUnion hne hmem
    refine ⟨D.leafAddr i, ?_, hmem⟩
    intro ξ
    simpa only [heq] using ThompsonGroupV.mkTreePair_smul_prependWord D R σ i ξ
  · rintro ⟨u, hu, hx⟩
    exact hu.mem_identityLocus hx

/-- The neutral locus in any chosen table is exactly its union of identity branches. -/
theorem identityLocus_mkTreePair (D R : BinaryTree Unit)
    (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    identityLocus (ThompsonGroupV.mkTreePair D R σ) =
      ⋃ i ∈ {i : Fin D.numLeaves | R.leafAddr (σ i) = D.leafAddr i},
        PiNat.wordCylinder (D.leafAddr i) := by
  ext x
  constructor
  · intro hx
    let i := D.leafIdx x
    have hm := D.mem_wordCylinder_leafAddr_leafIdx x
    have he : R.leafAddr (σ i) = D.leafAddr i := by
      by_contra hn
      apply hx
      rw [ThompsonGroupV.clopenSupport_mkTreePair]
      exact Set.mem_biUnion hn hm
    exact Set.mem_biUnion he hm
  · intro hx
    obtain ⟨i,hi,hm⟩ := Set.mem_iUnion₂.mp hx
    have h : Branch (ThompsonGroupV.mkTreePair D R σ) (D.leafAddr i) (R.leafAddr (σ i)) :=
      ThompsonGroupV.mkTreePair_smul_prependWord D R σ i
    change R.leafAddr (σ i) = D.leafAddr i at hi
    rw [hi] at h
    exact h.mem_identityLocus hm

/-- The identity germ is precisely pointwise fixation of an ambient cylinder. -/
theorem mem_identityLocus_iff_fixes_cylinder (g : V) (x : Cantor) :
    x ∈ identityLocus g ↔ ∃ u : Word, x ∈ PiNat.wordCylinder u ∧
      ∀ y ∈ PiNat.wordCylinder u, g • y = y := by
  rw [mem_identityLocus_iff_branch]
  constructor
  · rintro ⟨u,h,hx⟩
    exact ⟨u,hx,by rintro y ⟨ξ,rfl⟩; exact h ξ⟩
  · rintro ⟨u,hx,h⟩
    exact ⟨u,fun ξ => h _ (PiNat.prependWord_mem_wordCylinder u ξ),hx⟩

/-- Identity germs fix their base ray. -/
theorem smul_eq_of_mem_identityLocus {g : V} {x : Cantor} (hx : x ∈ identityLocus g) :
    g • x = x := by
  obtain ⟨u, h, ⟨ξ, rfl⟩⟩ := (mem_identityLocus_iff_branch g x).mp hx
  exact h ξ

/-- Identity germs have zero displacement. -/
theorem displacement_eq_zero_of_mem_identityLocus {g : V} {x : Cantor}
    (hx : x ∈ identityLocus g) : displacement g x = 0 := by
  obtain ⟨u, hu, hxu⟩ := (mem_identityLocus_iff_branch g x).mp hx
  rw [hu.displacement_eq hxu]
  simp [branchChange]

/-- On a fixed ray, zero displacement is equivalent to an ambient identity germ. -/
theorem mem_identityLocus_iff_fixed_and_zero (g : V) (x : Cantor) :
    x ∈ identityLocus g ↔ g • x = x ∧ displacement g x = 0 := by
  constructor
  · exact fun h => ⟨smul_eq_of_mem_identityLocus h, displacement_eq_zero_of_mem_identityLocus h⟩
  · rintro ⟨hfix, hz⟩
    obtain ⟨u, v, h, hx⟩ := exists_branch g x
    have hv : x ∈ PiNat.wordCylinder v := hfix ▸ h.smul_mem hx
    rw [h.displacement_eq hx, branchChange] at hz
    have hlen : u.length = v.length := by omega
    have heq : u = v := by
      rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hx hv with hp | hp
      · exact hp.eq_of_length_le hlen.ge
      · exact (hp.eq_of_length_le hlen.le).symm
    subst v
    exact h.mem_identityLocus hx

/-- The ambient identity-germ subgroup of a subgroup `G ≤ V`, at any ray. -/
def germKernel (G : Subgroup V) (x : Cantor) : Subgroup G where
  carrier := {g | x ∈ identityLocus (g : V)}
  one_mem' := (mem_identityLocus_iff_fixed_and_zero 1 x).mpr (by simp)
  mul_mem' := by
    intro g h hg hh
    change x ∈ identityLocus ((g : V) * (h : V))
    obtain ⟨hgf, hgz⟩ := (mem_identityLocus_iff_fixed_and_zero _ x).mp hg
    obtain ⟨hhf, hhz⟩ := (mem_identityLocus_iff_fixed_and_zero _ x).mp hh
    exact (mem_identityLocus_iff_fixed_and_zero _ x).mpr
      ⟨by rw [mul_smul, hhf, hgf], by rw [displacement_mul, hhf, hgz, hhz, add_zero]⟩
  inv_mem' := by
    intro g hg
    change x ∈ identityLocus (g : V) at hg
    change x ∈ identityLocus (g : V)⁻¹
    simpa only [identityLocus, ThompsonGroupV.clopenSupport_inv] using hg

@[simp] theorem mem_germKernel {G : Subgroup V} {x : Cantor} {g : G} :
    g ∈ germKernel G x ↔ x ∈ identityLocus (g : V) := Iff.rfl

/-- Joint identity-germ kernel, including the empty-tuple convention. -/
def jointKernel (G : Subgroup V) {ι : Type*} (T : ι → Cantor) : Subgroup G :=
  ⨅ i, germKernel G (T i)

@[simp] theorem mem_jointKernel {G : Subgroup V} {ι : Type*} {T : ι → Cantor} {g : G} :
    g ∈ jointKernel G T ↔ ∀ i, g ∈ germKernel G (T i) := by
  simp [jointKernel]

/-- Displacement on a fixed ray is additive under taking nonnegative powers. -/
theorem displacement_pow_of_fixed {g : V} {x : Cantor} (hf : g • x = x) (n : ℕ) :
    displacement (g ^ n) x = (n : ℤ) * displacement g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, displacement_mul, hf, ih, Nat.cast_succ, add_mul, one_mul]

/-- Conjugacy preserves the displacement at a fixed ray (with the ray moved by the conjugator). -/
theorem displacement_conj_of_fixed (g h : V) {x : Cantor} (hf : h • x = x) :
    displacement (g * h * g⁻¹) (g • x) = displacement h x := by
  rw [displacement_mul, inv_smul_smul, displacement_mul, hf, displacement_inv_image]
  omega

/-- The ambient identity locus transforms equivariantly under conjugacy. -/
theorem identityLocus_conj (g h : V) :
    identityLocus (g * h * g⁻¹) = g • identityLocus h := by
  ext x
  simp only [identityLocus, Set.mem_compl_iff, ThompsonGroupV.clopenSupport_conj,
    Set.mem_smul_set_iff_inv_smul_mem]

/-- Conjugation of the subgroup identity-germ membership relation. -/
theorem mem_germKernel_conj {G : Subgroup V} (g h : G) (x : Cantor) :
    g * h * g⁻¹ ∈ germKernel G ((g : V) • x) ↔ h ∈ germKernel G x := by
  change (g : V) • x ∈ identityLocus ((g : V) * (h : V) * (g : V)⁻¹) ↔
    x ∈ identityLocus (h : V)
  rw [identityLocus_conj, Set.mem_smul_set_iff_inv_smul_mem, inv_smul_smul]

/-- The manuscript's stabilizer displacement homomorphism to the additive integers,
represented in multiplicative notation for Lean's group-homomorphism API. -/
noncomputable def displacementHom (G : Subgroup V) (x : Cantor) :
    MulAction.stabilizer G x →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (displacement ((g : G) : V) x)
  map_one' := by
    change Multiplicative.ofAdd (displacement 1 x) = 1
    rw [displacement_one]
    rfl
  map_mul' g h := by
    have hf : (h : G) • x = x := h.property
    change ((h : G) : V) • x = x at hf
    change Multiplicative.ofAdd (displacement (((g : G) : V) * ((h : G) : V)) x) =
      Multiplicative.ofAdd (displacement ((g : G) : V) x) *
        Multiplicative.ofAdd (displacement ((h : G) : V) x)
    rw [displacement_mul, hf]
    rfl

/-- The kernel of displacement on the ray stabilizer is exactly the ambient germ kernel,
viewed as a subgroup of that stabilizer. -/
theorem displacementHom_ker (G : Subgroup V) (x : Cantor) :
    (displacementHom G x).ker = (germKernel G x).comap (MulAction.stabilizer G x).subtype := by
  ext g
  have hf : (g : G) • x = x := g.property
  change ((g : G) : V) • x = x at hf
  change Multiplicative.ofAdd (displacement ((g : G) : V) x) = 1 ↔
    x ∈ identityLocus ((g : G) : V)
  rw [mem_identityLocus_iff_fixed_and_zero]
  exact ⟨fun h => ⟨hf, h⟩, fun h => h.2⟩

/-- The germ quotient is identified with a subgroup of the integers by Mathlib's
first isomorphism theorem. The identification of its kernel with the manuscript's
ambient germ kernel is displacementHom_ker. -/
noncomputable def germQuotientEquivRange (G : Subgroup V) (x : Cantor) :
    (MulAction.stabilizer G x ⧸ (displacementHom G x).ker) ≃*
      (displacementHom G x).range :=
  QuotientGroup.quotientKerEquivRange (displacementHom G x)

/-- Eventual periodicity of a binary sequence (not periodicity under an action). -/
def EventuallyPeriodic (x : Cantor) : Prop :=
  ∃ k p : ℕ, 0 < p ∧ ∀ n : ℕ, k ≤ n → x (n + p) = x n

theorem prependWord_fixed_unique {w : Word} (hw : w ≠ []) {ξ η : Cantor}
    (hξ : PiNat.prependWord w ξ = ξ) (hη : PiNat.prependWord w η = η) : ξ = η := by
  have hp : 0 < w.length := List.length_pos_iff.mpr hw
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have eξ := congrFun hξ n
    have eη := congrFun hη n
    by_cases hn : n < w.length
    · rw [PiNat.prependWord_apply_of_lt hn] at eξ eη
      exact eξ.symm.trans eη
    · have hle : w.length ≤ n := by omega
      rw [PiNat.prependWord_apply_of_le hle] at eξ eη
      exact eξ.symm.trans ((ih (n - w.length) (by omega)).trans eη)

theorem eventuallyPeriodic_of_prepend_fix {w u : Word} {ξ : Cantor}
    (hw : w ≠ []) (h : PiNat.prependWord w ξ = ξ) :
    EventuallyPeriodic (PiNat.prependWord u ξ) := by
  refine ⟨u.length, w.length, List.length_pos_iff.mpr hw, ?_⟩
  intro n hn
  rw [PiNat.prependWord_apply_of_le (by omega : u.length ≤ n + w.length),
    PiNat.prependWord_apply_of_le hn]
  have e := congrFun h (w.length + (n - u.length))
  rw [PiNat.prependWord_apply_length_add] at e
  rw [show n + w.length - u.length = w.length + (n - u.length) by omega]
  exact e.symm

/-- Different comparable prefixes force a nonempty repeated word in the tail. -/
theorem exists_tail_period {u v : Word} (hne : u ≠ v)
    (hc : u <+: v ∨ v <+: u) :
    ∃ w : Word, w ≠ [] ∧ ∀ ξ : Cantor,
      PiNat.prependWord u ξ = PiNat.prependWord v ξ → PiNat.prependWord w ξ = ξ := by
  rcases hc with h | h
  · obtain ⟨w, rfl⟩ := h
    refine ⟨w, ?_, ?_⟩
    · rintro rfl
      exact hne (by simp)
    · intro ξ he
      rw [PiNat.prependWord_append] at he
      exact (PiNat.prependWord_injective u he).symm
  · obtain ⟨w, rfl⟩ := h
    refine ⟨w, ?_, ?_⟩
    · rintro rfl
      exact hne (by simp)
    · intro ξ he
      rw [PiNat.prependWord_append] at he
      exact PiNat.prependWord_injective v he

/-- An unequal branch has at most one fixed ray. -/
theorem Branch.fixed_unique {g : V} {u v : Word} {x y : Cantor}
    (h : Branch g u v) (hne : u ≠ v)
    (hx : x ∈ PiNat.wordCylinder u) (hy : y ∈ PiNat.wordCylinder u)
    (hfx : g • x = x) (hfy : g • y = y) : x = y := by
  have hxv := h.smul_mem hx
  rw [hfx] at hxv
  obtain ⟨w, hw, hp⟩ := exists_tail_period hne
    (PiNat.prefix_or_prefix_of_mem_wordCylinder hx hxv)
  obtain ⟨ξ, rfl⟩ := hx
  obtain ⟨η, rfl⟩ := hy
  rw [h ξ] at hfx
  rw [h η] at hfy
  rw [prependWord_fixed_unique hw (hp ξ hfx.symm) (hp η hfy.symm)]

theorem Branch.eventuallyPeriodic_of_fixed {g : V} {u v : Word} {x : Cantor}
    (h : Branch g u v) (hne : u ≠ v)
    (hx : x ∈ PiNat.wordCylinder u) (hf : g • x = x) : EventuallyPeriodic x := by
  have hxv := h.smul_mem hx
  rw [hf] at hxv
  obtain ⟨w, hw, hp⟩ := exists_tail_period hne
    (PiNat.prefix_or_prefix_of_mem_wordCylinder hx hxv)
  obtain ⟨ξ, rfl⟩ := hx
  rw [h ξ] at hf
  exact eventuallyPeriodic_of_prepend_fix hw (hp ξ hf.symm)

/-- The finite set of nonneutral fixed rays. -/
def activeFixed (g : V) : Set Cantor := {x | g • x = x ∧ x ∉ identityLocus g}

theorem activeFixed_eventuallyPeriodic {g : V} {x : Cantor} (hx : x ∈ activeFixed g) :
    EventuallyPeriodic x := by
  obtain ⟨u, v, h, hxu⟩ := exists_branch g x
  have hne : u ≠ v := by
    rintro rfl
    exact hx.2 (h.mem_identityLocus hxu)
  exact h.eventuallyPeriodic_of_fixed hne hxu hx.1

theorem activeFixed_finite (g : V) : (activeFixed g).Finite := by
  obtain ⟨D, R, σ, rfl⟩ := ThompsonGroupV.exists_mkTreePair g
  let a := ThompsonGroupV.mkTreePair D R σ
  let S := fun i : Fin D.numLeaves => activeFixed a ∩ PiNat.wordCylinder (D.leafAddr i)
  have hS : ∀ i, (S i).Finite := by
    intro i
    apply Set.Subsingleton.finite
    intro x hx y hy
    have h : Branch a (D.leafAddr i) (R.leafAddr (σ i)) :=
      ThompsonGroupV.mkTreePair_smul_prependWord D R σ i
    have hne : D.leafAddr i ≠ R.leafAddr (σ i) := by
      intro he
      rw [← he] at h
      exact hx.1.2 (h.mem_identityLocus hx.2)
    exact h.fixed_unique hne hx.2 hy.2 hx.1.1 hy.1.1
  apply (Set.finite_iUnion hS).subset
  intro x hx
  exact Set.mem_iUnion.mpr ⟨D.leafIdx x, hx, D.mem_wordCylinder_leafAddr_leafIdx x⟩

/-- The PiNat ultrametric, explicitly selected rather than globally installed. -/
noncomputable def cantorDist (x y : Cantor) : ℝ := @dist Cantor PiNat.dist x y

theorem firstDiff_prependWord (w : Word) {ξ η : Cantor} (hne : ξ ≠ η) :
    PiNat.firstDiff (PiNat.prependWord w ξ) (PiNat.prependWord w η) =
      w.length + PiNat.firstDiff ξ η := by
  have hn : PiNat.prependWord w ξ ≠ PiNat.prependWord w η :=
    fun h => hne (PiNat.prependWord_injective w h)
  apply le_antisymm
  · by_contra! hlt
    have h := PiNat.apply_eq_of_lt_firstDiff hlt
    rw [PiNat.prependWord_apply_length_add, PiNat.prependWord_apply_length_add] at h
    exact PiNat.apply_firstDiff_ne hne h
  · by_contra! hlt
    have h := PiNat.apply_firstDiff_ne hn
    by_cases hlt' : PiNat.firstDiff (PiNat.prependWord w ξ) (PiNat.prependWord w η) < w.length
    · rw [PiNat.prependWord_apply_of_lt hlt', PiNat.prependWord_apply_of_lt hlt'] at h
      exact h rfl
    · have hle : w.length ≤ PiNat.firstDiff (PiNat.prependWord w ξ) (PiNat.prependWord w η) :=
        by omega
      rw [PiNat.prependWord_apply_of_le hle, PiNat.prependWord_apply_of_le hle] at h
      exact h (PiNat.apply_eq_of_lt_firstDiff (by omega))

theorem cantorDist_prependWord (w : Word) (ξ η : Cantor) :
    cantorDist (PiNat.prependWord w ξ) (PiNat.prependWord w η) =
      (1 / 2 : ℝ) ^ w.length * cantorDist ξ η := by
  unfold cantorDist
  by_cases hn : ξ = η
  · subst η
    rw [PiNat.dist_self, PiNat.dist_self, mul_zero]
  · have hn' := fun h => hn (PiNat.prependWord_injective w h)
    rw [PiNat.dist_eq_of_ne hn', PiNat.dist_eq_of_ne hn, firstDiff_prependWord w hn, pow_add]

/-- Every branch has the exact similarity ratio stated in the manuscript. -/
theorem Branch.similarity {g : V} {u v : Word} {x y : Cantor}
    (h : Branch g u v) (hx : x ∈ PiNat.wordCylinder u) (hy : y ∈ PiNat.wordCylinder u) :
    cantorDist (g • x) (g • y) = (2 : ℝ) ^ (-displacement g x) * cantorDist x y := by
  rw [h.displacement_eq hx]
  obtain ⟨ξ, rfl⟩ := hx
  obtain ⟨η, rfl⟩ := hy
  rw [h ξ, h η, cantorDist_prependWord, cantorDist_prependWord]
  have hp : (2 : ℝ) ^ (-branchChange u v) * (1 / 2 : ℝ) ^ u.length =
      (1 / 2 : ℝ) ^ v.length := by
    rw [branchChange, neg_sub, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [zpow_natCast, div_eq_mul_inv]
    field_simp
    rw [← mul_pow, ← mul_pow]
    norm_num
  rw [← mul_assoc, hp]

/-- Initial word of a ray, in left-to-right order. -/
def initialWord (x : Cantor) (n : ℕ) : Word := (PiNat.res x n).reverse

@[simp] theorem prefix_length (x : Cantor) (n : ℕ) : (initialWord x n).length = n := by
  simp [initialWord, PiNat.res_length]

theorem mem_prefix (x : Cantor) (n : ℕ) : x ∈ PiNat.wordCylinder (initialWord x n) := by
  simp [initialWord]

/-- Every ray lies in a branch whose source has length at most L. -/
def SourceBound (g : V) (L : ℕ) : Prop :=
  ∀ x : Cantor, ∃ u v : Word, Branch g u v ∧ x ∈ PiNat.wordCylinder u ∧ u.length ≤ L

theorem exists_sourceBound (g : V) : ∃ L : ℕ, SourceBound g L := by
  obtain ⟨D, R, σ, rfl⟩ := ThompsonGroupV.exists_mkTreePair g
  classical
  refine ⟨Finset.univ.sup (fun i => (D.leafAddr i).length), ?_⟩
  intro x
  let i := D.leafIdx x
  exact ⟨D.leafAddr i, R.leafAddr (σ i),
    ThompsonGroupV.mkTreePair_smul_prependWord D R σ i,
    D.mem_wordCylinder_leafAddr_leafIdx x, Finset.le_sup (f := fun j => (D.leafAddr j).length) (Finset.mem_univ i)⟩

theorem SourceBound.mono {g : V} {L M : ℕ} (h : SourceBound g L) (hLM : L ≤ M) :
    SourceBound g M := by
  intro x
  obtain ⟨u,v,hu,hx,hl⟩ := h x
  exact ⟨u,v,hu,hx,hl.trans hLM⟩

theorem exists_common_sourceBound (g : V) :
    ∃ L : ℕ, 1 ≤ L ∧ SourceBound g L ∧ SourceBound g⁻¹ L := by
  obtain ⟨a, ha⟩ := exists_sourceBound g
  obtain ⟨b, hb⟩ := exists_sourceBound g⁻¹
  exact ⟨max 1 (max a b), by omega, ha.mono (by omega), hb.mono (by omega)⟩

/-- If a source word has sufficient length, one substitution leaves its variable tail untouched. -/
theorem SourceBound.branch_on_word {g : V} {L : ℕ} (h : SourceBound g L)
    {w : Word} (hw : L ≤ w.length) : ∃ v, Branch g w v := by
  let x := PiNat.prependWord w (fun _ => false)
  have hx : x ∈ PiNat.wordCylinder w := PiNat.prependWord_mem_wordCylinder _ _
  obtain ⟨u,v,hu,hxu,hlen⟩ := h x
  have hp : u <+: w := by
    rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hxu hx with hpre | hpre
    · exact hpre
    · rw [hpre.eq_of_length_le (hlen.trans hw)]
  obtain ⟨s,rfl⟩ := hp
  exact ⟨v ++ s, hu.refine s⟩

theorem cantorDist_le_one (x y : Cantor) : cantorDist x y ≤ 1 :=
  PiNat.dist_le_one x y

theorem cantorDist_nonneg (x y : Cantor) : 0 ≤ cantorDist x y :=
  PiNat.dist_nonneg x y

/-- Membership of a word cylinder is exactly the corresponding metric distance bound. -/
theorem mem_wordCylinder_iff_cantorDist_le {u : Word} {x y : Cantor}
    (hx : x ∈ PiNat.wordCylinder u) :
    y ∈ PiNat.wordCylinder u ↔ cantorDist y x ≤ (1/2 : ℝ)^u.length := by
  rw [← PiNat.cylinder_eq_wordCylinder hx]
  exact PiNat.mem_cylinder_iff_dist_le

/-- A source depth bound gives a global one-sided Lipschitz bound in the manuscript metric. -/
theorem SourceBound.lipschitz {g : V} {L : ℕ} (h : SourceBound g L) (x y : Cantor) :
    cantorDist (g • x) (g • y) ≤ (2 : ℝ)^L * cantorDist x y := by
  let w := initialWord x L
  have hx : x ∈ PiNat.wordCylinder w := mem_prefix x L
  have hlen : w.length = L := prefix_length x L
  obtain ⟨v,hv⟩ := h.branch_on_word (show L ≤ w.length by omega)
  have hp : (2 : ℝ)^L * (1/2 : ℝ)^L = 1 := by rw [← mul_pow]; norm_num
  by_cases hy : y ∈ PiNat.wordCylinder w
  · obtain ⟨ξ, eξ⟩ := hx
    obtain ⟨η, eη⟩ := hy
    rw [← eξ, ← eη, hv ξ, hv η, cantorDist_prependWord, cantorDist_prependWord, hlen, ← mul_assoc, hp, one_mul]
    exact mul_le_of_le_one_left (cantorDist_nonneg _ _) (pow_le_one₀ (by norm_num) (by norm_num))
  · have hxy : (1/2 : ℝ)^L < cantorDist y x := by
      have := mt (mem_wordCylinder_iff_cantorDist_le hx).mpr hy
      rw [hlen] at this
      exact lt_of_not_ge this
    have hc : cantorDist y x = cantorDist x y := PiNat.dist_comm y x
    rw [hc] at hxy
    calc
      _ ≤ 1 := cantorDist_le_one _ _
      _ = (2 : ℝ)^L * (1/2 : ℝ)^L := hp.symm
      _ ≤ (2 : ℝ)^L * cantorDist x y := mul_le_mul_of_nonneg_left hxy.le (by positivity)

/-- The ambient action is globally bi-Lipschitz for the indicated metric. -/
theorem exists_biLipschitz_bound (g : V) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x y : Cantor,
      K⁻¹ * cantorDist x y ≤ cantorDist (g • x) (g • y) ∧
        cantorDist (g • x) (g • y) ≤ K * cantorDist x y := by
  obtain ⟨L, _, hg, hi⟩ := exists_common_sourceBound g
  refine ⟨(2 : ℝ)^L, one_le_pow₀ (by norm_num), ?_⟩
  intro x y
  refine ⟨?_, hg.lipschitz x y⟩
  have h := hi.lipschitz (g • x) (g • y)
  rw [inv_smul_smul, inv_smul_smul] at h
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using h)

end Trichotomy
