import SphereBottleneck
import FiniteGraphOfGroups
import DynamicalTrichotomy

/-! M8c ends with an unconditional quasi-isometry for the Cayley graph.
The algebraic end of M8d is proved in FiniteGraphOfGroups. The intervening
quasi-tree to proper tree-action implication is isolated as an explicit
hypothesis, never registered as an axiom. -/
namespace Trichotomy
open Set SimpleGraph
open scoped Pointwise

/-- A finitely generated subgroup with finite germ kernel has a Cayley
graph admitting a (1,R) quasi-isometry onto a tree. -/
theorem finite_germKernel_exists_quasiTree {G : Subgroup V} (hG : G.FG)
    {x : Cantor} (hk : Finite (germKernel G x)) :
    ∃ S : Set G, S.Finite ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤ ∧
      ∃ R : ℕ, ((rightCayley S).sphereClusterTree 1).IsTree ∧
        (rightCayley S).IsNatGraphQuasiIsometry ((rightCayley S).sphereClusterTree 1)
          1 R ((rightCayley S).sphereClusterMap 1) := by
  obtain ⟨S,hS,hsym,hgen,L,hpos,hL⟩ := exists_finite_symmetric_branchGenerators hG
  let _ : Fact S.Finite := ⟨hS⟩
  let Q := rightCayley S
  have htrans (a : G) : ∃ e : Q ≃g Q, e a = 1 :=
    ⟨rightCayleyMulRightIso S a⁻¹,by change a*a⁻¹ = 1; simp⟩
  have hd (a : G) : Q.degree a ≤ Q.degree 1 := by
    obtain ⟨e,he⟩ := htrans a
    have hh := e.degree_eq a
    rw [he] at hh
    exact hh.ge
  obtain ⟨R,hT,hqi⟩ := regularTreeMap_exists_quasiIsometry_tree
    (connected_rightCayley_of_closure_eq_top hgen) 1 htrans hd
    (liftedForest_component_isTree _) (liftOrbitMapToTree_fibers hgen hL x hk)
    (liftOrbitMapToTree_edgeWalk hgen hL x) (component_ballBound (liftedForest_ballBound L) _)
  exact ⟨S,hS,hsym,hgen,R,hT,hqi⟩

/-- A convenient group-level geometric conclusion; this concerns an
actual Cayley graph, not an arbitrary abstract (non-equivariant) tree action. -/
def HasQuasiTreeCayley (G : Type*) [Group G] : Prop :=
  ∃ S : Set G, S.Finite ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤ ∧
    ∃ R : ℕ, ((rightCayley S).sphereClusterTree 1).IsTree ∧
      (rightCayley S).IsNatGraphQuasiIsometry ((rightCayley S).sphereClusterTree 1)
        1 R ((rightCayley S).sphereClusterMap 1)

theorem finite_germKernel_hasQuasiTreeCayley {G : Subgroup V} (hG : G.FG)
    {x : Cantor} (hk : Finite (germKernel G x)) : HasQuasiTreeCayley G :=
  finite_germKernel_exists_quasiTree hG hk

/-- Unconditional strengthening of the M7 dynamical trichotomy. -/
theorem quasiTree_trichotomy {G : Subgroup V} (hG : G.FG) :
    HasQuasiTreeCayley G ∨ EmbedsIn Z2 G ∨
      (∃ p : ℕ, p.Prime ∧ EmbedsIn (Lamplighter p) G) := by
  rcases dynamical_trichotomy hG with ⟨x,hx⟩ | h
  · exact Or.inl (finite_germKernel_hasQuasiTreeCayley hG hx)
  · exact Or.inr h

/-- Finite groups already satisfy Proposition 6.1 without any bridge. -/
theorem finite_subgroup_virtuallyFree (G : Subgroup V) [Finite G] :
    Group.IsVirtuallyFree G := inferInstance

/-- Remaining M8d interface: the quasi-tree converse for the particular
class of groups at issue. A proof of this proposition is still needed.
It is a transparent definition of a proposition, not an axiom. -/
def QuasiTreeConverseForV : Prop :=
  ∀ (G : Subgroup V), G.FG → HasQuasiTreeCayley G → Group.IsVirtuallyFree G

/-- Proposition 6.1, conditional only on the explicit missing converse.
All the hypotheses of that converse are now proved above. -/
theorem finite_germKernel_virtuallyFree_relative {G : Subgroup V} (hG : G.FG)
    {x : Cantor} (hk : Finite (germKernel G x))
    (hbridge : QuasiTreeConverseForV) : Group.IsVirtuallyFree G :=
  hbridge G hG (finite_germKernel_hasQuasiTreeCayley hG hk)

end Trichotomy
