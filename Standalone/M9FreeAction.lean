import M9Algebra

/-! M9: torsion-free case of M8d. The same certified structure-tree
construction gives freeness, rather than only virtual freeness, because
finite stabilizers in a torsion-free group are trivial. -/
namespace SimpleGraph
open Set TauCeti
universe u

/-- A torsion-free group acting on a simple tree with finite vertex stabilizers
acts freely and without inversions. No cocompactness is needed. -/
theorem isFreeGroup_of_torsionFree_simpleTreeAction {U Γ : Type*}
    [Group Γ] [IsMulTorsionFree Γ] [MulAction Γ U] (Q : SimpleGraph U)
    [Q.IsIsometricAction Γ] (hT : Q.IsTree)
    [∀ x : U, Finite (MulAction.stabilizer Γ x)] : IsFreeGroup Γ := by
  let _ : MulAction Γ Q.Dart := m8DartAction Q
  let _ : Q.toSerreGraph.IsGraphAction Γ := m8SerreGraphAction Q
  have hfree (g : Γ) (x : U) (hx : g • x = x) : g = 1 := by
    let a : MulAction.stabilizer Γ x := ⟨g,hx⟩
    exact IsOfFinOrder.eq_one' ((MulAction.stabilizer Γ x).subtype_injective.isOfFinOrder_iff.mpr
      (isOfFinOrder_of_finite a))
  let _ : Q.toSerreGraph.HasNoInversions Γ := ⟨fun g d he => by
    have h1 : g • d.fst = d.snd := congrArg (fun e : Q.Dart => e.fst) he
    have h2 : g • d.snd = d.fst := congrArg (fun e : Q.Dart => e.snd) he
    have hsq : g^2 • d.fst = d.fst := by rw [pow_two,mul_smul,h1,h2]
    have hg : g = 1 := (isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,hfree _ _ hsq⟩).eq_one'
    exact d.adj.ne ((one_smul Γ d.fst).symm.trans (hg ▸ h1))⟩
  obtain ⟨_,_,_,⟨e⟩⟩ := Q.toSerreGraph.exists_freeGroupEquiv_of_free Γ
    ((SimpleGraph.isTree_toSerreGraph_iff Q).mpr hT) hfree
  exact (FreeGroupBasis.ofRepr e).isFreeGroup

/-- Torsion-free variant of the M8d sphere-bottleneck theorem. -/
theorem isFreeGroup_of_torsionFree_sphere_bottleneck
    {U Γ : Type u} [Group Γ] [IsMulTorsionFree Γ] [MulAction Γ U] {Q : SimpleGraph U}
    [Q.LocallyFinite] [Q.IsIsometricAction Γ]
    (hc : Q.Connected) (r : U)
    (htrans : ∀ a : U, ∃ g : Γ, g • a = r)
    (hfree : ∀ x : U, Function.Injective (fun g : Γ => g • x))
    (R : ℕ) (hR : ∀ u v : U, (hd : Q.dist r u = Q.dist r v) →
       (Q.induce {z : U | Q.dist r u ≤ Q.dist r z}).Reachable
        ⟨u,by simp⟩ ⟨v,by exact hd.le⟩ → Q.dist u v ≤ R) :
    IsFreeGroup Γ := by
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
  exact isFreeGroup_of_torsionFree_simpleTreeAction S.cutTree S.cutTree_isTree

end SimpleGraph

namespace Trichotomy
open Set SimpleGraph
open scoped Pointwise

/-- A torsion-free group with a Cayley graph quasi-isometric to a tree is free. -/
theorem isFreeGroup_of_torsionFree_mulCayley_quasiTree {G W : Type*} [Group G]
    [IsMulTorsionFree G] {S : Set G} (hS : S.Finite)
    {T : SimpleGraph W} (hT : T.IsTree) {L C : ℕ} {f : G → W}
    (hQ : (mulCayley S).IsNatGraphQuasiIsometry T L C f) : IsFreeGroup G := by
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
  exact isFreeGroup_of_torsionFree_sphere_bottleneck
    (hQ.connected_iff.mpr hT.connected) 1 ht hf (6*L*(L+C)+3*C)
    (fun u v hd hr => hQ.sphere_bottleneck_le_of_isTree hT 1 u v hd hr)

/-- The finite germ kernel supplies the required Cayley quasi-isometry. -/
theorem isFreeGroup_of_torsionFree_finite_germKernel {G : Subgroup V}
    [IsMulTorsionFree G] (hG : G.FG) {x : Cantor}
    (hk : Finite (germKernel G x)) : IsFreeGroup G := by
  obtain ⟨S,hS,_,_,R,hT,hqi⟩ := finite_germKernel_hasQuasiTreeCayley hG hk
  let e := (rightCayleyInvIso S).symm
  apply isFreeGroup_of_torsionFree_mulCayley_quasiTree hS hT
    (f := (rightCayley S).sphereClusterMap 1 ∘ e) (L := 1) (C := R)
  refine ⟨?_,?_,?_⟩
  · intro a b hab
    have hh := hqi.1 (e a) (e b) (by rwa [e.edist_eq])
    simpa only [Function.comp_apply,e.edist_eq] using hh
  · intro a b hab
    have hh := hqi.2.1 (e a) (e b) hab
    simpa only [Function.comp_apply,e.edist_eq] using hh
  · intro y
    obtain ⟨a,ha⟩ := hqi.2.2 y
    exact ⟨e.symm a,by simpa only [Function.comp_apply,e.apply_symm_apply] using ha⟩

end Trichotomy
