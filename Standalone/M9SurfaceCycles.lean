import M9CycleArithmetic
import PaperLib.GroupTheory.Quotient.SurfaceRACG
import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex

/-! The graphs of the explicit PaperLib surface embeddings are cycles of
length 2g+2 (orientable) and k+2 (nonorientable). We verify the no-square
and no-triangle conditions directly, without relying on a geometric
identification outside Lean. -/
namespace Trichotomy
open TauCeti.SurfaceGroup SimpleGraph

def orientableCycleIndex {g : ℕ} : OrientableRACGVertex g → ℕ
  | .v0 => 0
  | .v1 => 1
  | .u m => 2+2*m.val
  | .p n => 3+2*n.val

theorem orientableCycleIndex_injective (g : ℕ) :
    Function.Injective (@orientableCycleIndex g) := by
  intro x y he
  cases x <;> cases y <;> simp only [orientableCycleIndex] at he
  all_goals first | rfl | (congr 1; apply Fin.ext; omega) | omega

theorem orientableCycleIndex_lt {g : ℕ} (x : OrientableRACGVertex g) :
    orientableCycleIndex x < 2*g+2 := by
  cases x <;> simp only [orientableCycleIndex] <;> omega

theorem orientableCycleAdj {g : ℕ} {a b : OrientableRACGVertex g}
    (h : (orientableRACGGraph g).Adj a b) :
    CycleAdj (2*g+2) (orientableCycleIndex a) (orientableCycleIndex b) := by
  cases a <;> cases b <;>
    simp only [orientableRACGGraph_def,orientableCycleIndex,CycleAdj] at *
  all_goals first | contradiction | (simp only [true_or,or_true,true_and] <;> first | trivial | omega) | omega

def nonorientableCycleIndex {g : ℕ} : NonorientableRACGVertex g → ℕ
  | .z => 0
  | .w j => j.val+1

theorem nonorientableCycleIndex_injective (g : ℕ) :
    Function.Injective (@nonorientableCycleIndex g) := by
  intro x y he
  cases x <;> cases y <;> simp only [nonorientableCycleIndex] at he
  all_goals first | rfl | (congr 1; apply Fin.ext; omega) | omega

theorem nonorientableCycleIndex_lt {g : ℕ} (x : NonorientableRACGVertex g) :
    nonorientableCycleIndex x < g+2 := by
  cases x <;> simp only [nonorientableCycleIndex] <;> omega

theorem nonorientableCycleAdj {g : ℕ} {a b : NonorientableRACGVertex g}
    (h : (nonorientableRACGGraph g).Adj a b) :
    CycleAdj (g+2) (nonorientableCycleIndex a) (nonorientableCycleIndex b) := by
  cases a <;> cases b <;> simp only [nonorientableRACGGraph_def,nonorientableCycleIndex,CycleAdj] at *
  all_goals first
    | contradiction
    | (rcases h with rfl | rfl <;> simp [Fin.val_last])
    | omega

theorem orientableRACG_hasChordalFourCycles {g : ℕ} (hg : 2 ≤ g) :
    (orientableRACGGraph g).HasChordalFourCycles := by
  intro a b c d _ hac _ _ hbd _ hab hbc hcd hda
  exact False.elim (cycle_no_four (by omega)
    (orientableCycleIndex_lt a) (orientableCycleIndex_lt b)
    (orientableCycleIndex_lt c) (orientableCycleIndex_lt d)
    (fun h => hac (orientableCycleIndex_injective g h))
    (fun h => hbd (orientableCycleIndex_injective g h))
    (orientableCycleAdj hab) (orientableCycleAdj hbc) (orientableCycleAdj hcd) (orientableCycleAdj hda))

theorem nonorientableRACG_hasChordalFourCycles {g : ℕ} (hg : 3 ≤ g) :
    (nonorientableRACGGraph g).HasChordalFourCycles := by
  intro a b c d _ hac _ _ hbd _ hab hbc hcd hda
  exact False.elim (cycle_no_four (by omega)
    (nonorientableCycleIndex_lt a) (nonorientableCycleIndex_lt b)
    (nonorientableCycleIndex_lt c) (nonorientableCycleIndex_lt d)
    (fun h => hac (nonorientableCycleIndex_injective g h))
    (fun h => hbd (nonorientableCycleIndex_injective g h))
    (nonorientableCycleAdj hab) (nonorientableCycleAdj hbc)
    (nonorientableCycleAdj hcd) (nonorientableCycleAdj hda))

theorem orientableRACG_no_triangle {g : ℕ} (hg : 2 ≤ g)
    {a b c : OrientableRACGVertex g}
    (hab : (orientableRACGGraph g).Adj a b)
    (hbc : (orientableRACGGraph g).Adj b c)
    (hca : (orientableRACGGraph g).Adj c a) : False :=
  cycle_no_triangle (by omega)
    (orientableCycleIndex_lt a) (orientableCycleIndex_lt b) (orientableCycleIndex_lt c)
    (orientableCycleAdj hab) (orientableCycleAdj hbc) (orientableCycleAdj hca)

theorem nonorientableRACG_no_triangle {g : ℕ} (hg : 3 ≤ g)
    {a b c : NonorientableRACGVertex g}
    (hab : (nonorientableRACGGraph g).Adj a b)
    (hbc : (nonorientableRACGGraph g).Adj b c)
    (hca : (nonorientableRACGGraph g).Adj c a) : False :=
  cycle_no_triangle (by omega)
    (nonorientableCycleIndex_lt a) (nonorientableCycleIndex_lt b) (nonorientableCycleIndex_lt c)
    (nonorientableCycleAdj hab) (nonorientableCycleAdj hbc) (nonorientableCycleAdj hca)

end Trichotomy
