import M9FreeAction
import PaperLib.Topology.MetricSpace.QuasiIsometry
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic

/-! Round metric-space quasi-isometry constants to the natural-number
convention used by the M8 structure-tree construction. -/
namespace SimpleGraph

theorem Connected.exists_natGraphQuasiIsometry {U W : Type*}
    {Q : SimpleGraph U} {T : SimpleGraph W} (hQ : Q.Connected) (hT : T.Connected)
    {L C : ℝ} {f : U → W}
    (h : @Metric.IsQuasiIsometry U W hQ.metricSpace.toPseudoMetricSpace
      hT.metricSpace.toPseudoMetricSpace L C f) :
    ∃ l c : ℕ, Q.IsNatGraphQuasiIsometry T l c f := by
  let _ : MetricSpace U := hQ.metricSpace
  let _ : MetricSpace W := hT.metricSpace
  let l := ⌈L⌉₊
  let c := ⌈max C (L*C)⌉₊
  have hl : L ≤ (l : ℝ) := Nat.le_ceil _
  have hc : C ≤ (c : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hc' : L*C ≤ (c : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have hL : 0 < L := h.isQuasiIsometricEmbedding.pos
  have up (x y : U) : T.dist (f x) (f y) ≤ l * Q.dist x y + c := by
    have hh := h.isQuasiIsometricEmbedding.dist_le x y
    simp only [Connected.metricSpace_dist_eq] at hh
    have ht : (T.dist (f x) (f y) : ℝ) ≤ (l : ℝ) * (Q.dist x y : ℝ) + (c : ℝ) :=
      hh.trans (add_le_add (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) hc)
    exact_mod_cast ht
  have down (x y : U) : Q.dist x y ≤ l * T.dist (f x) (f y) + c := by
    have hh := h.isQuasiIsometricEmbedding.le_dist x y
    simp only [Connected.metricSpace_dist_eq] at hh
    have h' : (Q.dist x y : ℝ) ≤ L*(T.dist (f x) (f y) : ℝ) + L*C := by
      have hh' : L⁻¹ * (Q.dist x y : ℝ) ≤ (T.dist (f x) (f y) : ℝ) + C := by linarith
      have hm := mul_le_mul_of_nonneg_left hh' hL.le
      rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul, mul_add] at hm
      exact hm
    have ht := h'.trans (add_le_add (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) hc')
    exact_mod_cast ht
  refine ⟨l,c,?_,?_,?_⟩
  · intro x y _
    rw [← (hQ x y).coe_dist_eq_edist,← (hT (f x) (f y)).coe_dist_eq_edist]
    exact_mod_cast up x y
  · intro x y _
    rw [← (hQ x y).coe_dist_eq_edist,← (hT (f x) (f y)).coe_dist_eq_edist]
    exact_mod_cast down x y
  · intro w
    obtain ⟨x,hx⟩ := h.2 w
    have hnat : T.dist (f x) w ≤ c := by
      simp only [Connected.metricSpace_dist_eq] at hx
      exact_mod_cast hx.trans hc
    exact ⟨x,by rw [← (hT (f x) w).coe_dist_eq_edist]; exact_mod_cast hnat⟩

end SimpleGraph
