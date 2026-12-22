import FReal.Shared.ProperTreeAction

/-! The quasi-tree converse for Cayley graphs, independent of any specific Thompson group. -/
namespace SimpleGraph
open Set
universe u

theorem virtuallyFree_of_free_transitive_sphere_bottleneck
    {U Γ : Type u} [Group Γ] [MulAction Γ U] {Q : SimpleGraph U}
    [Q.LocallyFinite] [Q.IsIsometricAction Γ]
    (hc : Q.Connected) (r : U)
    (htrans : ∀ a : U, ∃ g : Γ, g • a = r)
    (hfree : ∀ x : U, Function.Injective (fun g : Γ => g • x))
    (R : ℕ) (hR : ∀ u v : U, (hd : Q.dist r u = Q.dist r v) →
       (Q.induce {z : U | Q.dist r u ≤ Q.dist r z}).Reachable
        ⟨u,by simp⟩ ⟨v,by exact hd.le⟩ → Q.dist u v ≤ R) :
    Group.IsVirtuallyFree Γ := by
  classical
  have ht (a : U) : ∃ e : Q ≃g Q, e a = r := by
    obtain ⟨g,hg⟩ := htrans a
    exact ⟨Q.mulActionIso g,hg⟩
  have hqt : Q.IsQuasiTransitiveAction Γ := by
    refine ⟨?_,inferInstance⟩
    let f : Unit → MulAction.orbitRel.Quotient Γ U := fun _ => Quotient.mk _ r
    apply Finite.of_surjective f
    intro q
    induction q using Quotient.inductionOn with | _ a =>
    obtain ⟨g,hg⟩ := htrans a
    exact ⟨(),Quotient.sound ⟨g,hg⟩⟩
  obtain ⟨k,hsep⟩ := exists_uniform_endSeparator_of_sphere_bottleneck hc r ht R hR
  obtain ⟨D,hD⟩ := exists_uniform_bondRadius (G := Q) r ht k
  obtain ⟨S,hbond,hinv,hfin,hcard,hsepS⟩ :=
    exists_nested_endSeparating_of_uniform_endSeparator hc Γ hqt hD hsep
  let _ : Nonempty U := hc.nonempty
  let _ : MulAction Γ S.TreeVertex := S.treeVertexAction hinv
  let _ : S.cutTree.IsIsometricAction Γ := S.m8_tree_isometric hinv
  let _ : ∀ O : S.TreeVertex, Finite (MulAction.stabilizer Γ O) := fun O =>
    S.finite_vertexStabilizer_of_finite_coarseFiber hinv hfree O
      (S.coarseFiber_nonempty hc hD hbond hcard O)
      (S.coarseFiber_finite_of_separates_ends hinv hc r htrans R hR hD hbond hcard hsepS O)
  exact virtuallyFree_of_simpleTreeAction S.cutTree S.cutTree_isTree (S.finite_dartOrbits hinv hfin)

end SimpleGraph

namespace ThompsonLean
open Set SimpleGraph
open scoped Pointwise

/-- A Cayley graph quasi-isometric to a tree implies virtual freeness.
Transfer by inversion to the left-translation invariant Cayley
graph, with the usual regular left action. -/
theorem virtuallyFree_of_rightCayley_quasiTree {G W : Type*} [Group G]
    {S : Set G} (hS : S.Finite) (_hgen : Subgroup.closure S = ⊤)
    {T : SimpleGraph W} (hT : T.IsTree) {L C : ℕ} {f : G → W}
    (hQ : (rightCayley S).IsNatGraphQuasiIsometry T L C f) :
    Group.IsVirtuallyFree G := by
  classical
  let Q := mulCayley S
  let _ : Fact S.Finite := ⟨hS⟩
  let e := (rightCayleyInvIso S).symm
  let _ : Q.LocallyFinite := fun a => by
    let j : Q.neighborSet a → (rightCayley S).neighborSet (e a) := fun b =>
      ⟨e b.val,e.map_rel_iff.mpr b.property⟩
    let _ := Finite.of_injective j (fun b c h => Subtype.ext (e.injective
      (congrArg (fun z : (rightCayley S).neighborSet (e a) => z.val) h)))
    exact Fintype.ofFinite _
  let _ : Q.IsIsometricAction G := ⟨fun g {a b} => mulCayley_adj_mul_iff_right⟩
  have ht : ∀ a : G, ∃ g : G, g • a = 1 := fun a => ⟨a⁻¹,by change a⁻¹*a = 1; simp⟩
  have hf : ∀ x : G, Function.Injective (fun g : G => g • x) := fun x g h he => by
    change g*x = h*x at he
    exact mul_right_cancel he
  have hqi : Q.IsNatGraphQuasiIsometry T L C (f ∘ e) := by
    refine ⟨?_,?_,?_⟩
    · intro a b hab
      have hh := hQ.1 (e a) (e b) (by rwa [e.edist_eq])
      simpa only [Function.comp_apply,e.edist_eq] using hh
    · intro a b hab
      have hh := hQ.2.1 (e a) (e b) hab
      simpa only [Function.comp_apply,e.edist_eq] using hh
    · intro y
      obtain ⟨a,ha⟩ := hQ.2.2 y
      exact ⟨e.symm a,by simpa only [Function.comp_apply,e.apply_symm_apply] using ha⟩
  exact virtuallyFree_of_free_transitive_sphere_bottleneck
    (hqi.connected_iff.mpr hT.connected) 1 ht hf (6*L*(L+C)+3*C)
    (fun u v hd hr => hqi.sphere_bottleneck_le_of_isTree hT 1 u v hd hr)

end ThompsonLean
