import M9SurfaceCycles
import M9RACGColorKernel

/-! A proper nonzero Klein-four coloring of a triangle-free RACG makes
its kernel torsion-free. The explicit surface embeddings are contained
in the kernels of such colorings. -/
namespace Trichotomy
open Set SimpleGraph TauCeti.SurfaceGroup

def orientableColor {g : ℕ} : OrientableRACGVertex g → ColorGroup
  | .v0 | .u _ => Multiplicative.ofAdd (1,0)
  | .v1 | .p _ => Multiplicative.ofAdd (0,1)

def nonorientableColor {k : ℕ} : NonorientableRACGVertex k → ColorGroup
  | .z => Multiplicative.ofAdd (1,0)
  | .w j => Multiplicative.ofAdd (if j.val % 2 = 0 then 0 else 1,1)

theorem orientableColor_ne_one {g : ℕ} (a : OrientableRACGVertex g) :
    orientableColor a ≠ 1 := by cases a <;> simp only [orientableColor] <;> decide

theorem orientableColor_proper {g : ℕ} {a b : OrientableRACGVertex g}
    (h : (orientableRACGGraph g).Adj a b) : orientableColor a ≠ orientableColor b := by
  cases a <;> cases b <;> first | exact False.elim h | (simp only [orientableColor]; decide)

theorem nonorientableColor_ne_one {g : ℕ} (a : NonorientableRACGVertex g) :
    nonorientableColor a ≠ 1 := by
  cases a with
  | z => simp only [nonorientableColor]; decide
  | w j => simp only [nonorientableColor]; split_ifs <;> decide

theorem nonorientableColor_proper {g : ℕ} {a b : NonorientableRACGVertex g}
    (h : (nonorientableRACGGraph g).Adj a b) : nonorientableColor a ≠ nonorientableColor b := by
  cases a <;> cases b
  · exact False.elim h
  · simp only [nonorientableColor]; split_ifs <;> decide
  · simp only [nonorientableColor]; split_ifs <;> decide
  · simp only [nonorientableColor]
    have h' := (nonorientableRACGGraph_adj_w_w g _ _).mp h
    split_ifs <;> first | decide | omega

theorem orientableColor_Q_one (g : ℕ) (j : Fin (g+1)) :
    racgColorHom (orientableRACGGraph g) orientableColor (orientableRACGQ g j) = 1 := by
  cases j using Fin.cases with
  | zero => simp
  | succ i => rw [orientableRACGQ_succ,map_mul,racgColorHom_simple,racgColorHom_simple]
              exact color_mul_self _

theorem orientableColor_image_one (g : ℕ) (x : Orientable g 0) :
    racgColorHom (orientableRACGGraph g) orientableColor (Orientable.toRACGHom g x) = 1 := by
  let f := (racgColorHom (orientableRACGGraph g) orientableColor).comp (Orientable.toRACGHom g)
  have he : f = 1 := by
    apply Orientable.hom_ext
    · intro i
      change racgColorHom (orientableRACGGraph g) orientableColor (Orientable.toRACGHom g (Orientable.a g 0 i)) = 1
      rw [Orientable.toRACGHom_a,map_inv,map_mul,map_mul,map_mul,map_inv,
        orientableColor_Q_one,racgColorHom_simple,racgColorHom_simple]
      simp only [one_mul,inv_one,mul_one,orientableColor,color_mul_self]
    · intro i
      change racgColorHom (orientableRACGGraph g) orientableColor (Orientable.toRACGHom g (Orientable.b g 0 i)) = 1
      rw [Orientable.toRACGHom_b,map_inv,map_mul,map_inv,orientableColor_Q_one,orientableColor_Q_one]
      simp
    · intro j; exact j.elim0
  exact DFunLike.congr_fun he x

theorem nonorientableColor_image_one (g : ℕ) (x : Nonorientable g 0) :
    racgColorHom (nonorientableRACGGraph g) nonorientableColor (Nonorientable.toRACGHom g x) = 1 := by
  let f := (racgColorHom (nonorientableRACGGraph g) nonorientableColor).comp (Nonorientable.toRACGHom g)
  have he : f = 1 := by
    apply Nonorientable.hom_ext
    · intro i
      change racgColorHom (nonorientableRACGGraph g) nonorientableColor
        (Nonorientable.toRACGHom g (Nonorientable.c g 0 i)) = 1
      rw [Nonorientable.toRACGHom_c,map_mul,map_mul,racgColorHom_simple,racgColorHom_simple,racgColorHom_simple]
      simp only [nonorientableColor,Fin.val_castSucc,Fin.val_succ]
      split_ifs <;> first | decide | omega
    · intro j; exact j.elim0
  exact DFunLike.congr_fun he x

theorem orientable_surface_torsionFree {g : ℕ} (hg : 2 ≤ g) : IsMulTorsionFree (Orientable g 0) := by
  apply IsMulTorsionFree.of_not_isOfFinOrder
  intro x hx ht
  apply hx
  apply Orientable.toRACGHom_injective g
  rw [map_one]
  exact racgColor_detects_torsion _ orientableColor
    (orientableRACG_no_triangle hg) orientableColor_ne_one orientableColor_proper
    ((Orientable.toRACGHom_injective g).isOfFinOrder_iff.mpr ht) (orientableColor_image_one g x)

theorem nonorientable_surface_torsionFree {g : ℕ} (hg : 3 ≤ g) : IsMulTorsionFree (Nonorientable g 0) := by
  apply IsMulTorsionFree.of_not_isOfFinOrder
  intro x hx ht
  apply hx
  apply Nonorientable.toRACGHom_injective g
  rw [map_one]
  exact racgColor_detects_torsion _ nonorientableColor
    (nonorientableRACG_no_triangle hg) nonorientableColor_ne_one nonorientableColor_proper
    ((Nonorientable.toRACGHom_injective g).isOfFinOrder_iff.mpr ht) (nonorientableColor_image_one g x)

end Trichotomy
