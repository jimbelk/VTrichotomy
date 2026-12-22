import FReal.Shared.QuasiTree
import VirtuallyFreeBridge

/-! M8d/e integration. The general quasi-tree converse now lives in the
authoritative shared library. The manuscript-specific conclusion remains here.
The pre-promotion kernel-checked source is archived in M8PrivateCheckpoint. -/
namespace Trichotomy
open Set SimpleGraph
open scoped Pointwise

/-- Compatibility interface for the proof now shared with Jim. -/
theorem virtuallyFree_of_rightCayley_quasiTree {G W : Type*} [Group G]
    {S : Set G} (hS : S.Finite) (hgen : Subgroup.closure S = ⊤)
    {T : SimpleGraph W} (hT : T.IsTree) {L C : ℕ} {f : G → W}
    (hQ : (rightCayley S).IsNatGraphQuasiIsometry T L C f) :
    Group.IsVirtuallyFree G :=
  ThompsonLean.virtuallyFree_of_rightCayley_quasiTree hS hgen hT hQ

theorem virtuallyFree_of_hasQuasiTreeCayley {G : Type*} [Group G]
    (h : HasQuasiTreeCayley G) : Group.IsVirtuallyFree G := by
  obtain ⟨S,hS,_,hgen,R,hT,hqi⟩ := h
  exact virtuallyFree_of_rightCayley_quasiTree hS hgen hT hqi

theorem quasiTreeConverseForV : QuasiTreeConverseForV :=
  fun _ _ h => virtuallyFree_of_hasQuasiTreeCayley h

/-- Proposition 6.1, with no remaining geometric hypothesis. -/
theorem finite_germKernel_virtuallyFree {G : Subgroup V} (hG : G.FG)
    {x : Cantor} (hk : Finite (germKernel G x)) : Group.IsVirtuallyFree G :=
  finite_germKernel_virtuallyFree_relative hG hk quasiTreeConverseForV

/-- The manuscript's trichotomy. The alternatives need not be mutually exclusive. -/
theorem subgroup_trichotomy {G : Subgroup V} (hG : G.FG) :
    Group.IsVirtuallyFree G ∨ EmbedsIn Z2 G ∨
      (∃ p : ℕ, p.Prime ∧ EmbedsIn (Lamplighter p) G) := by
  rcases quasiTree_trichotomy hG with h | h
  · exact Or.inl (virtuallyFree_of_hasQuasiTreeCayley h)
  · exact Or.inr h

end Trichotomy
