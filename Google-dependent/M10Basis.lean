import M10Cosets

/-! The free basis and coset witnesses in Theorem 9.5. -/
namespace Trichotomy.Algorithm
open Set Program
variable {T : Type} {k : ℕ}

abbrev BasisTrial (T : Type) := Σ k : ℕ,
  (Fin k → List T) × List (List T) × List (List (Letter k)) × Positive

def basisCheck (letters : List T) (tab : T → Table) (d : BasisTrial T) : Bool :=
  let F := d.2.1
  let c := d.2.2.2.2
  transitions letters tab F d.2.2.1 d.2.2.2.1 &&
    noRelation (program (alphabet d.1) (tables (basisTables tab F)) c.1).grammar c.2

variable {G : Subgroup V} {letters : List T} {tab : T → Table} {σ : T → V}

/-- The output consists of words representing the images of a free basis,
and words meeting every left coset of the image. -/
def BasisOutput (I : Input G letters tab σ) (F : Fin k → List T) (R : List (List T)) : Prop :=
  ∃ φ : FreeGroup (Fin k) →* G, Function.Injective φ ∧ φ.range.FiniteIndex ∧
    (∀ i, (φ (FreeGroup.of i) : V) = eval σ (F i)) ∧
    ∀ g : G, ∃ r ∈ R, ∃ z, g = I.inG r * φ z

set_option maxHeartbeats 800000 in
theorem Input.basis_sound (I : Input G letters tab σ) {d : BasisTrial T}
    (hd : basisCheck letters tab d = true) : BasisOutput I d.2.1 ([] :: d.2.2.1) := by
  obtain ⟨k,F,R,W,c⟩ := d
  change (transitions letters tab F R W &&
    noRelation (program (Algorithm.alphabet k) (tables (basisTables tab F)) c.1).grammar c.2) = true at hd
  obtain ⟨ht,hn⟩ := Bool.and_eq_true_iff.mp hd
  let φ := FreeGroup.lift fun i => I.inG (F i)
  have he (z : FreeGroup (Fin k)) : (φ z : V) = FreeGroup.lift (basisValues σ F) z := by
    exact FreeGroup.lift_unique (G.subtype.comp φ)
      (fun i => by simp [φ,Input.inG,basisValues])
  have hi : Function.Injective φ := by
    apply (MonoidHom.ker_eq_bot_iff φ).mp
    apply eq_bot_iff.mpr
    intro z hz
    have hz' : φ z = 1 := hz
    have h₁ : eval (signed (basisValues σ F)) z.toWord = 1 := by
      rw [signed_eval,FreeGroup.mk_toWord,← he,hz']; rfl
    have hg := (germ_grammar alphabet_all (signed_correct (I.basis_correct F)) c.1 z.toWord).mpr
      (by rw [h₁]; exact (branch_one _).mem_identityLocus (mem_prefix _ 0))
    have h₂ := noRelation_sound hn _ hg
    rw [FreeGroup.mk_toWord] at h₂
    exact h₂
  have hc (g : G) : ∃ r ∈ ([]::R), ∃ z, g = I.inG r * φ z := by
    obtain ⟨r,hr,z,hz⟩ := I.cover ht g
    rw [← he] at hz
    exact ⟨r,hr,z,Subtype.ext hz⟩
  refine ⟨φ,hi,I.index_of_cover φ hc,?_,hc⟩
  intro i
  rw [he,FreeGroup.lift_apply_of]
  rfl

set_option maxHeartbeats 800000 in
theorem Input.basis_complete (I : Input G letters tab σ) (hv : Group.IsVirtuallyFree G) :
    ∃ d, basisCheck letters tab d = true := by
  classical
  let _ : Group.FG G := (Group.fg_iff_subgroup_fg _).mpr I.fg
  obtain ⟨H,k,hH,⟨e⟩⟩ := (Group.isVirtuallyFree_iff_exists_mulEquiv_freeGroupFin G).mp hv
  let _ := hH
  choose F hF using fun i : Fin k => I.onto (e (FreeGroup.of i) : G)
  have he (z : FreeGroup (Fin k)) : FreeGroup.lift (basisValues σ F) z = ((e z : G) : V) :=
    (FreeGroup.lift_unique (G.subtype.comp (H.subtype.comp e.toMonoidHom))
      (fun i => (hF i).symm)).symm
  obtain ⟨R,W,hW⟩ := I.transitions_exist H e he
  let J := H.map G.subtype
  let j : H ≃* J := H.equivMapOfInjective G.subtype G.subtype_injective
  let _ : Group.FG H := Subgroup.fg_of_index_ne_zero H
  have hj : J.FG := (Group.fg_iff_subgroup_fg J).mp
    (Group.fg_of_surjective (f := j.toMonoidHom) j.surjective)
  let _ : IsMulTorsionFree J := (j.symm.trans e.symm).injective.isMulTorsionFree
    (j.symm.trans e.symm).toMonoidHom
  have hvj : Group.IsVirtuallyFree J := (hv.subgroup H).of_mulEquiv j
  obtain ⟨x,hx⟩ := (virtuallyFree_iff_exists_finite_germKernel hj).mp hvj
  obtain ⟨y,hy,hk⟩ := periodic_trivial_germ_witness hj hx
  obtain ⟨r,rfl⟩ := ray_complete hy
  let L := (program (Algorithm.alphabet k) (tables (basisTables tab F)) r).grammar
  have hL : TrivialImage L := by
    intro w hw
    have hg := (germ_grammar alphabet_all (signed_correct (I.basis_correct F)) r w).mp hw
    rw [signed_eval,he] at hg
    have hh : j (e (FreeGroup.mk w)) ∈ germKernel J (ray r) := hg
    rw [hk,Subgroup.mem_bot] at hh
    apply (e.trans j).injective
    rw [map_one]
    exact hh
  obtain ⟨b,hb⟩ := noRelation_complete hL
  exact ⟨⟨k,F,R,W,r,b⟩,Bool.and_eq_true_iff.mpr ⟨hW,hb⟩⟩

variable {n : ℕ}

theorem basis_terminates {t : Fin n → Table} (h : ValidTables t) (hy : decideVF t h = true) :
    ∃ d, basisCheck (alphabet n) (tables t) d = true := by
  obtain ⟨f,hf⟩ := h
  exact (literal_input hf).basis_complete ((decideVF_correct hf).mp hy)

def findBasis (t : Fin n → Table) (h : ValidTables t) (hy : decideVF t h = true) :
    BasisTrial (Letter n) :=
  (seek (basisCheck (alphabet n) (tables t)) (basis_terminates h hy)).val

theorem findBasis_correct {t : Fin n → Table} {f : Fin n → V}
    (h : ∀ i, Represents (t i) (f i)) (hy : decideVF t ⟨f,h⟩ = true) :
    let d := findBasis t ⟨f,h⟩ hy
    BasisOutput (literal_input h) d.2.1 ([] :: d.2.2.1) := by
  exact (literal_input h).basis_sound
    (seek (basisCheck (alphabet n) (tables t)) (basis_terminates ⟨f,h⟩ hy)).property

end Trichotomy.Algorithm
