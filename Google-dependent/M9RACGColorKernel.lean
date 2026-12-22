import M9CorollariesCore
import PaperLib.GroupTheory.Coxeter.RightAngledTorsion
import PaperLib.GroupTheory.Geometric.RightAngledArtin.InversionMedian

namespace Trichotomy
open Set SimpleGraph

abbrev ColorGroup := Multiplicative (ZMod 2 × ZMod 2)

theorem color_mul_self (x : ColorGroup) : x*x = 1 := by
  change x.toAdd + x.toAdd = 0
  have h2 : (2 : ZMod 2) = 0 := by decide
  ext <;> change _ + _ = 0 <;> rw [← two_mul,h2,zero_mul]

noncomputable def racgColorHom {U : Type*} (Q : SimpleGraph U) (c : U → ColorGroup) :
    Q.RightAngledCoxeterGroup →* ColorGroup :=
  Q.racgLift c (fun x => color_mul_self (c x)) (fun _ => Commute.all _ _)

@[simp] theorem racgColorHom_simple {U : Type*} (Q : SimpleGraph U) (c : U → ColorGroup) (v : U) :
    racgColorHom Q c (Q.racgSimple v) = c v := by
  exact Q.racgLift_racgSimple c (fun x => color_mul_self (c x)) (fun _ => Commute.all _ _) v

theorem color_mul_ne_one {x y : ColorGroup} (h : x ≠ y) : x*y ≠ 1 := by
  intro he
  apply h
  calc
    x = x*(y*y) := by rw [color_mul_self,mul_one]
    _ = y := by rw [← mul_assoc,he,one_mul]

/-- Every clique in a triangle-free graph has cardinality at most two,
in a form suitable for the finset product theorem. -/
theorem clique_finset_empty_single_pair {U : Type*} [DecidableEq U] (Q : SimpleGraph U)
    (htri : ∀ {a b c : U}, Q.Adj a b → Q.Adj b c → Q.Adj c a → False)
    (T : Finset U) (hT : Q.IsClique (T : Set U)) :
    T = ∅ ∨ (∃ a : U, T = {a}) ∨ ∃ a b : U, a ≠ b ∧ Q.Adj a b ∧ T = {a,b} := by
  classical
  by_cases hn : T.Nonempty
  · obtain ⟨a,ha⟩ := hn
    by_cases hn' : ∃ b ∈ T, b ≠ a
    · obtain ⟨b,hb,hba⟩ := hn'
      have hab := hT ha hb hba.symm
      refine Or.inr (Or.inr ⟨a,b,hba.symm,hab,?_⟩)
      ext x
      simp only [Finset.mem_insert,Finset.mem_singleton]
      refine ⟨fun hx => ?_,fun h => h.elim (fun h => h ▸ ha) (fun h => h ▸ hb)⟩
      by_contra h
      push Not at h
      exact htri hab (hT hb hx h.2.symm) (hT hx ha h.1)
    · refine Or.inr (Or.inl ⟨a,?_⟩)
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx => by_contra fun h => hn' ⟨x,hx,h⟩,fun h => h ▸ ha⟩
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hn)

/-- The coloring detects any nonidentity torsion element. This uses the
kernel-checked Coxeter torsion-conjugation and clique parabolic theorems. -/
theorem racgColor_detects_torsion {U : Type*} (Q : SimpleGraph U) (c : U → ColorGroup)
    (htri : ∀ {a b c : U}, Q.Adj a b → Q.Adj b c → Q.Adj c a → False)
    (hnz : ∀ a, c a ≠ 1) (hproper : ∀ {a b}, Q.Adj a b → c a ≠ c b)
    {w : Q.RightAngledCoxeterGroup} (hw : IsOfFinOrder w)
    (hzero : racgColorHom Q c w = 1) : w = 1 := by
  classical
  obtain ⟨u,J,hfin,hmem⟩ := PaperLib.CoxeterSystem.exists_conj_mem_parabolic_finite_of_isOfFinOrder
    Q.rightAngledCoxeterSystem hw
  have hJ := PaperLib.SimpleGraph.RightAngledCoxeterGroup.isClique_of_finite_parabolic Q hfin
  have hz : racgColorHom Q c (u⁻¹*w*u) = 1 := by
    rw [map_mul,map_mul,map_inv,hzero,mul_one,inv_mul_cancel]
  obtain ⟨T,_,hT,hprod⟩ := Q.exists_finset_prod_of_mem_parabolic hJ hmem
  have he : u⁻¹*w*u = 1 := by
    rw [hprod] at hz ⊢
    rcases clique_finset_empty_single_pair Q htri T hT with h | ⟨a,h⟩ | ⟨a,b,hab,hadj,h⟩
    · subst T; exact Q.racgProd_empty _
    · subst T
      have hh : Q.racgProd {a} hT = Q.racgSimple a := by
        simp [SimpleGraph.racgProd]
      rw [hh,racgColorHom_simple] at hz
      exact (hnz a hz).elim
    · subst T
      have hs : Q.IsClique (({b} : Finset U) : Set U) := by simp
      have hh : Q.racgProd {a,b} hT = Q.racgSimple a * Q.racgSimple b := by
        rw [Q.racgProd_insert (by simpa using hab) hT hs]
        simp [SimpleGraph.racgProd]
      rw [hh,map_mul,racgColorHom_simple,racgColorHom_simple] at hz
      exact (color_mul_ne_one (hproper hadj) hz).elim
  have h' := congrArg (fun z => u*z*u⁻¹) he
  simpa [mul_assoc] using h'

end Trichotomy
