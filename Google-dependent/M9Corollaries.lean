import M9CorollariesCore
import M9Hyperbolic
import M9VirtuallyFreeGeometry

/-! M9: all six conditions of Corollary 1.2, and the torsion-free hyperbolic
consequence. Theorem 1.1 is subgroup_trichotomy in QuasiTreeConverse, and
Theorem 1.3 is finite_tuple_criterion in M9CorollariesCore. -/
namespace Trichotomy
open TauCeti

theorem virtuallyFree_iff_wordHyperbolic {G : Subgroup V} (hG : G.FG) :
    Group.IsVirtuallyFree G ↔ IsWordHyperbolicGroup G :=
  ⟨virtuallyFree_wordHyperbolic ((Group.fg_iff_subgroup_fg G).mpr hG),
    fun h => (virtuallyFree_iff_noZ2_noPrimeLamplighter hG).mpr
      ⟨wordHyperbolic_noZ2 h,wordHyperbolic_noPrimeLamplighter h⟩⟩

/-- Corollary 1.2, using (i) as the common reference condition. This is
equivalent to pairwise equivalence of the six listed conditions. -/
theorem characterizations_of_virtual_freeness {G : Subgroup V} (hG : G.FG) :
    (Group.IsVirtuallyFree G ↔ IsWordHyperbolicGroup G) ∧
    (Group.IsVirtuallyFree G ↔ NoZ2 G ∧ NoInfiniteTorsion G) ∧
    (Group.IsVirtuallyFree G ↔ AllAbelianVirtuallyCyclic G) ∧
    (Group.IsVirtuallyFree G ↔ NoZ2 G ∧ NoPrimeLamplighter G) ∧
    (Group.IsVirtuallyFree G ↔ ∃ x : Cantor, Finite (germKernel G x)) :=
  ⟨virtuallyFree_iff_wordHyperbolic hG,virtuallyFree_iff_noZ2_noInfiniteTorsion hG,
    virtuallyFree_iff_allAbelianVirtuallyCyclic hG,
    virtuallyFree_iff_noZ2_noPrimeLamplighter hG,
    virtuallyFree_iff_exists_finite_germKernel hG⟩

theorem torsionFree_wordHyperbolic_subgroup_isFreeGroup {G : Subgroup V}
    [IsMulTorsionFree G] (hG : IsWordHyperbolicGroup G) : IsFreeGroup G := by
  have hfg : Group.FG G := hG.1
  exact torsionFree_virtuallyFree_isFreeGroup hfg
    ((virtuallyFree_iff_wordHyperbolic ((Group.fg_iff_subgroup_fg G).mp hfg)).mpr hG)

end Trichotomy
