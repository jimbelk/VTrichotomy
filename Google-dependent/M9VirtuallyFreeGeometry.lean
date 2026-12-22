import M9MetricToGraph
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.VirtuallyFreeTree

/-! A general torsion-free virtually free group result for finitely generated
groups. We use PaperLib's tree quasi-isometry, round its constants and
apply M8's structure-tree construction with trivial vertex stabilizers. -/
namespace Trichotomy
open Set SimpleGraph

theorem torsionFree_virtuallyFree_isFreeGroup {G : Type*} [Group G]
    [IsMulTorsionFree G] (hG : Group.FG G) (hV : Group.IsVirtuallyFree G) :
    IsFreeGroup G := by
  obtain ⟨S,hgen,hS⟩ := Group.fg_iff.mp hG
  obtain ⟨W,_,T,hT,L,C,f,hqi⟩ := hV.exists_isQuasiIsometry_isTree hS hgen
  rw [← Group.mulCayley_metricSpace_eq_wordMetricSpace hgen] at hqi
  obtain ⟨l,c,hq⟩ := (Group.connected_mulCayley hgen).exists_natGraphQuasiIsometry hT.connected hqi
  exact isFreeGroup_of_torsionFree_mulCayley_quasiTree hS hT hq

end Trichotomy
