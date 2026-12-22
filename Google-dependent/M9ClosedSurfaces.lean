import M9Corollaries
import M9SurfaceTorsion
import TauCeti.GroupTheory.SurfaceGroup.Closed
import PaperLib.GroupTheory.Geometric.RightAngledArtin.GromovHyperbolic

/-! Nonembedding of closed hyperbolic surface groups. Rather than
formalizing the geometric uniformization/asphericity argument, we use
the library's injective homomorphisms into RACGs of cycle graphs and
Moussong's theorem to exclude Z², the coloring proof for torsion freeness,
and TauCeti's proof that the closed surface presentations are not free. -/
namespace Trichotomy
open TauCeti.SurfaceGroup SimpleGraph

private theorem finiteGeneratorPresentedGroup_fg {A : Type*} [Finite A]
    (rels : Set (FreeGroup A)) : Group.FG (PresentedGroup rels) :=
  Group.fg_iff.mpr ⟨Set.range PresentedGroup.of,PresentedGroup.closure_range_of rels,Set.finite_range _⟩

theorem orientable_surface_noZ2 {g : ℕ} (hg : 2 ≤ g) : NoZ2 (Orientable g 0) := by
  rintro ⟨f,hf⟩
  have hh := (orientableRACG_hasChordalFourCycles hg).isWordHyperbolicGroup_rightAngledCoxeterGroup
  exact wordHyperbolic_noZ2 hh ⟨(Orientable.toRACGHom g).comp f,
    (Orientable.toRACGHom_injective g).comp hf⟩

theorem nonorientable_surface_noZ2 {g : ℕ} (hg : 3 ≤ g) : NoZ2 (Nonorientable g 0) := by
  rintro ⟨f,hf⟩
  have hh := (nonorientableRACG_hasChordalFourCycles hg).isWordHyperbolicGroup_rightAngledCoxeterGroup
  exact wordHyperbolic_noZ2 hh ⟨(Nonorientable.toRACGHom g).comp f,
    (Nonorientable.toRACGHom_injective g).comp hf⟩

/-- Closed orientable hyperbolic surface groups (genus at least two)
do not embed in Thompson's group V. -/
theorem orientable_closed_surface_not_embedsIn_V {g : ℕ} (hg : 2 ≤ g) :
    ¬ EmbedsIn (Orientable g 0) V := by
  let _ : Group.FG (Orientable g 0) := finiteGeneratorPresentedGroup_fg _
  let _ : IsMulTorsionFree (Orientable g 0) := orientable_surface_torsionFree hg
  exact not_embedsIn_V_of_noZ2_torsionFree_notFree
    (orientable_surface_noZ2 hg) (Orientable.not_isFreeGroup (by omega))

/-- Closed nonorientable hyperbolic surface groups (genus at least three)
do not embed in Thompson's group V. -/
theorem nonorientable_closed_surface_not_embedsIn_V {g : ℕ} (hg : 3 ≤ g) :
    ¬ EmbedsIn (Nonorientable g 0) V := by
  let _ : Group.FG (Nonorientable g 0) := finiteGeneratorPresentedGroup_fg _
  let _ : IsMulTorsionFree (Nonorientable g 0) := nonorientable_surface_torsionFree hg
  exact not_embedsIn_V_of_noZ2_torsionFree_notFree
    (nonorientable_surface_noZ2 hg) (Nonorientable.not_isFreeGroup (by omega))

end Trichotomy
