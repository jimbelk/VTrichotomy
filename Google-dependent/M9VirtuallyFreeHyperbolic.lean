import M9VirtuallyFreeGeometry
import PaperLib.Topology.GeodesicQuasiIsometry
import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.CombGeodesicRay.Basic

namespace Trichotomy
open Set TauCeti

/-- Virtually free finitely generated groups are word hyperbolic, using the
quasi-isometry into a tree already proved in PaperLib. -/
theorem virtuallyFree_wordHyperbolic {H : Type*} [Group H]
    (hfg : Group.FG H) (hv : Group.IsVirtuallyFree H) : IsWordHyperbolicGroup H := by
  let _ := hfg
  obtain ⟨S,hS⟩ := Group.exists_isFiniteSymmGenSet H
  obtain ⟨W,_,T,hT,L,C,f,hf⟩ := hv.exists_isQuasiIsometricEmbedding_isTree hS.finite hS.closure_eq_top
  let _ : MetricSpace W := hT.connected.metricSpace
  let _ : Metric.IsRoughlyGeodesic W := hT.connected.isRoughlyGeodesic
  have hh : Metric.IsGromovHyperbolicWith 0 W := by
    apply Metric.isGromovHyperbolicWith_iff_four_point.mpr
    refine ⟨le_rfl,fun x y z w => ?_⟩
    simp only [SimpleGraph.Connected.metricSpace_dist_eq, mul_zero, add_zero]
    exact_mod_cast hT.dist_add_dist_le_max x y z w
  let _ : Metric.IsGromovHyperbolic W := hh.isGromovHyperbolic
  have hmetric : hS.wordMetricSpace = Group.wordMetricSpace hS.closure_eq_top := by
    apply MetricSpace.ext
    apply Dist.ext
    funext a b
    rw [hS.wordMetricSpace_dist]
    change (Group.cayleyWordDist S a b : ℝ) = (Group.signedWordDist S a b : ℝ)
    rw [← hS.dist_mulCayley_eq_cayleyWordDist,Group.mulCayley_dist_eq_signedWordDist hS.closure_eq_top]
  apply isWordHyperbolicGroup_of_isQuasiIsometricEmbedding hS (f := f) (L := L) (C := C)
  rw [hmetric]
  exact hf

end Trichotomy
