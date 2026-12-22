import M10Reduced
import Mathlib.Logic.Encodable.Pi

/-! The finite transition test for the left coset list, and its converse. -/
namespace Trichotomy.Algorithm
open Set
variable {T : Type} {k : ℕ}

def basisTables (tab : T → Table) (F : Fin k → List T) (i : Fin k) := wordTable tab (F i)
def basisValues (σ : T → V) (F : Fin k → List T) (i : Fin k) := eval σ (F i)

def transitions (letters : List T) (tab : T → Table) (F : Fin k → List T)
    (R : List (List T)) (W : List (List (Letter k))) : Bool :=
  letters.all fun t => ([] :: R).all fun r => ([] :: R).any fun r' => W.any fun u =>
    same (wordTable tab (t::r))
      (compose (wordTable tab r') (wordTable (tables (basisTables tab F)) u))

variable {G : Subgroup V} {letters : List T} {tab : T → Table} {σ : T → V}
  {F : Fin k → List T} {R : List (List T)} {W : List (List (Letter k))}

def Input.inG (I : Input G letters tab σ) (w : List T) : G := ⟨_,I.member w⟩

theorem Input.basis_correct (I : Input G letters tab σ) (F : Fin k → List T) (i : Fin k) :
    Represents (basisTables tab F i) (basisValues σ F i) :=
  wordTable_correct I.table _

theorem Input.transitions_iff (I : Input G letters tab σ) :
    transitions letters tab F R W = true ↔
      ∀ t ∈ letters, ∀ r ∈ ([]::R), ∃ r' ∈ ([]::R), ∃ u ∈ W,
        eval σ (t::r) = eval σ r' * FreeGroup.lift (basisValues σ F) (FreeGroup.mk u) := by
  simp only [transitions,List.all_eq_true,List.any_eq_true]
  have he (t : T) (r r' : List T) (u : List (Letter k)) :
      same (wordTable tab (t::r))
        (compose (wordTable tab r') (wordTable (tables (basisTables tab F)) u)) = true ↔
      eval σ (t::r) = eval σ r' * FreeGroup.lift (basisValues σ F) (FreeGroup.mk u) := by
    rw [(wordTable_correct I.table _).same_iff
      ((wordTable_correct I.table _).compose (wordTable_correct (signed_correct (I.basis_correct F)) _)),
      signed_eval]
  simp only [he]

theorem Input.cover (I : Input G letters tab σ) (ht : transitions letters tab F R W = true)
    (g : G) : ∃ r ∈ ([]::R), ∃ z : FreeGroup (Fin k),
      (g : V) = eval σ r * FreeGroup.lift (basisValues σ F) z := by
  obtain ⟨w,hw⟩ := I.onto g
  rw [← hw]
  clear hw
  induction w with
  | nil => exact ⟨[],List.mem_cons_self,1,by simp⟩
  | cons t w ih =>
    obtain ⟨r,hr,z,hz⟩ := ih
    obtain ⟨r',hr',u,_,hu⟩ := I.transitions_iff.mp ht t (I.alphabet _) r hr
    refine ⟨r',hr',FreeGroup.mk u * z,?_⟩
    change σ t * eval σ w = _
    change σ t * eval σ r = _ at hu
    rw [hz,← mul_assoc,hu,mul_assoc,map_mul]

theorem Input.index_of_cover (I : Input G letters tab σ)
    (φ : FreeGroup (Fin k) →* G)
    (hc : ∀ g : G, ∃ r ∈ ([]::R), ∃ z, g = I.inG r * φ z) : φ.range.FiniteIndex := by
  let S := {r | r ∈ ([]::R)}
  let _ : Finite S := ([]::R).finite_toSet.to_subtype
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective (fun r : S => (↑(I.inG r.val) : G ⧸ φ.range))
  intro q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨r,hr,z,hz⟩ := hc g
  exact ⟨⟨r,hr⟩,QuotientGroup.eq.mpr ⟨z,by rw [hz]; simp⟩⟩

theorem Input.representatives (I : Input G letters tab σ)
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ R : List (List T), ∀ g : G, ∃ r ∈ ([]::R), (I.inG r)⁻¹ * g ∈ H := by
  classical
  have he (q : G ⧸ H) : ∃ w, (↑(I.inG w) : G ⧸ H) = q := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨w,hw⟩ := I.onto g
    exact ⟨w,congrArg (QuotientGroup.mk (s := H)) (show I.inG w = g from Subtype.ext hw)⟩
  choose r hr using he
  let _ : Finite (G ⧸ H) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  refine ⟨(finite_range r).toFinset.toList,fun g =>
    ⟨r g,List.mem_cons_of_mem _ (Finset.mem_toList.mpr
      (by simp)),QuotientGroup.eq.mp (hr g)⟩⟩

theorem Input.transitions_exist (I : Input G letters tab σ)
    (H : Subgroup G) [H.FiniteIndex] (e : FreeGroup (Fin k) ≃* H)
    (he : ∀ z, FreeGroup.lift (basisValues σ F) z = ((e z : G) : V)) :
    ∃ R W, transitions letters tab F R W = true := by
  classical
  obtain ⟨R,hR⟩ := I.representatives H
  let S := {t // t ∈ letters} × {r // r ∈ ([]::R)}
  let _ := letters.finite_toSet.to_subtype
  let _ := ([]::R).finite_toSet.to_subtype
  have ht (a : S) : ∃ u : List (Letter k), ∃ r' ∈ ([]::R),
      eval σ (a.1.val::a.2.val) = eval σ r' * FreeGroup.lift (basisValues σ F) (FreeGroup.mk u) := by
    let w := a.1.val :: a.2.val
    obtain ⟨r,hr,hg⟩ := hR (I.inG w)
    obtain ⟨z,hz⟩ := e.surjective ⟨_,hg⟩
    refine ⟨z.toWord,r,hr,?_⟩
    rw [FreeGroup.mk_toWord,he,hz]
    change eval σ w = eval σ r * ((eval σ r)⁻¹ * eval σ w)
    simp
  choose u hu using ht
  refine ⟨R,(finite_range u).toFinset.toList,I.transitions_iff.mpr ?_⟩
  intro t ht r hr
  let a : S := (⟨t,ht⟩,⟨r,hr⟩)
  obtain ⟨r',hr',he'⟩ := hu a
  exact ⟨r',hr',u a,Finset.mem_toList.mpr (by simp),he'⟩

end Trichotomy.Algorithm
