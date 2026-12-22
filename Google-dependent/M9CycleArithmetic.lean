import M9CorollariesCore

namespace Trichotomy

def CycleAdj (N i j : ℕ) : Prop :=
  i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = N) ∨ (j = 0 ∧ i+1 = N)

theorem cycle_no_triangle {N a b c : ℕ} (hN : 4 ≤ N)
    (ha : a < N) (hb : b < N) (hc : c < N)
    (hab : CycleAdj N a b) (hbc : CycleAdj N b c) (hca : CycleAdj N c a) : False := by
  unfold CycleAdj at *
  omega

theorem cycle_no_four {N a b c d : ℕ} (hN : 5 ≤ N)
    (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N)
    (hac : a ≠ c) (hbd : b ≠ d)
    (hab : CycleAdj N a b) (hbc : CycleAdj N b c)
    (hcd : CycleAdj N c d) (hda : CycleAdj N d a) : False := by
  unfold CycleAdj at *
  omega

end Trichotomy
