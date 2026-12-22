import LiftedTree
import RegularTreeMap

/-! M8a–b, specialization to the actual Cayley graph.
The tree decomposition also provides the first step of M8c directly. -/
namespace Trichotomy
open Set SimpleGraph
open scoped Pointwise

theorem trivalent_mooreBound (L : ℕ) : mooreBoundOdd 3 L = 1+3*(2^L-1) := by
  have h := mooreBoundOdd_mul_sub_two (D := L) (Δ := 3) (by decide)
  norm_num at h
  have hp : 1 ≤ 2^L := Nat.one_le_pow L 2 (by decide)
  omega

theorem liftedForest_ballBound (L : ℕ) :
    BallBound liftedForest L (1+3*(2^L-1)) := by
  intro v
  refine ⟨liftedForest.finite_metricBall v L,?_⟩
  rw [← trivalent_mooreBound]
  exact liftedForest.ncard_metricBall_le_mooreBoundOdd (fun w => (liftedForest_degree w).le) v L

theorem component_ballBound {A : Type*} {T : SimpleGraph A} {L N : ℕ}
    (h : BallBound T L N) (C : T.ConnectedComponent) :
    BallBound C.toSimpleGraph L N := by
  intro v
  let incl : C.toSimpleGraph →g T := ⟨Subtype.val,fun h => h⟩
  let j : C.toSimpleGraph.metricBall v L → T.metricBall v.val L := fun w =>
    ⟨w.val.val,by
      obtain ⟨p,hp⟩ := mem_metricBall_iff_exists_walk.mp w.property
      exact mem_metricBall_iff_exists_walk.mpr ⟨p.map incl,by simpa using hp⟩⟩
  have hj : Function.Injective j := fun a b he =>
    Subtype.ext (Subtype.ext (show a.val.val = b.val.val from congrArg (fun z : T.metricBall v.val L => z.val) he))
  let _ := (h v.val).1.to_subtype
  let _ := Finite.of_injective j hj
  exact ⟨Set.toFinite _,(Nat.card_le_card_of_injective j hj).trans (h v.val).2⟩

noncomputable def liftOrbitComponent {G : Subgroup V} (x : Cantor) :
    liftedForest.ConnectedComponent := liftedForest.connectedComponentMk (liftOrbitMap G x 1)

noncomputable def liftOrbitMapToTree {G : Subgroup V} {S : Set G} {L : ℕ}
    (hGen : Subgroup.closure S = ⊤) (hL : ∀ s ∈ S, BranchSumBound (s : V) L)
    (x : Cantor) (g : G) : (liftOrbitComponent (G := G) x).supp :=
  ⟨liftOrbitMap G x g,(ConnectedComponent.sound (liftOrbitMap_image_one_component hGen hL x g)).symm⟩

theorem liftOrbitMapToTree_fibers {G : Subgroup V} {S : Set G} {L : ℕ}
    (hGen : Subgroup.closure S = ⊤) (hL : ∀ s ∈ S, BranchSumBound (s : V) L)
    (x : Cantor) (hk : Finite (germKernel G x)) :
    FibersBounded (liftOrbitMapToTree hGen hL x) (Nat.card (germKernel G x)) := by
  intro v
  have he : {g : G | liftOrbitMapToTree hGen hL x g = v} = {g : G | liftOrbitMap G x g = v.val} := by
    ext g
    constructor
    · intro h; exact congrArg Subtype.val h
    · intro h; exact Subtype.ext h
  rw [he]
  exact liftOrbitMap_fibers G x hk v.val

theorem liftOrbitMapToTree_edgeWalk {G : Subgroup V} {S : Set G} {L : ℕ}
    (hGen : Subgroup.closure S = ⊤) (hL : ∀ s ∈ S, BranchSumBound (s : V) L)
    (x : Cantor) :
    EdgeWalkBound (rightCayley S) (liftOrbitComponent (G := G) x).toSimpleGraph
      (liftOrbitMapToTree hGen hL x) L := by
  intro g h he
  obtain ⟨p,hp⟩ := liftOrbitMap_edge_walk hL x he
  let C := liftOrbitComponent (G := G) x
  have hsub : ∀ v ∈ p.support, v ∈ C.supp := by
    intro v hv
    have hr := p.reachable_of_mem_support p.start_mem_support hv
    have hg : liftedForest.connectedComponentMk (liftOrbitMap G x g) = C :=
      (liftOrbitMapToTree hGen hL x g).property
    exact (ConnectedComponent.sound hr).symm.trans hg
  refine ⟨p.induce C.supp hsub,?_⟩
  exact (Walk.length_induce hsub).le.trans hp

theorem liftOrbitMap_exact_nonempty_fiber (G : Subgroup V) (x : Cantor) (g : G) :
    ({h : G | liftOrbitMap G x h = liftOrbitMap G x g} : Set G).ncard =
      Nat.card (germKernel G x) :=
  Nat.card_congr (liftOrbitMap_fiber_equiv G x g)

/-- Exact separation-profile bound in Proposition 6.1, with the
manuscript's left multiplication adjacency. -/
theorem liftOrbitMap_separationProfile_le {G : Subgroup V} {S : Set G} {L : ℕ}
    (hGen : Subgroup.closure S = ⊤) (hL : ∀ s ∈ S, BranchSumBound (s : V) L)
    (x : Cantor) (hk : Finite (germKernel G x)) (r : ℝ) :
    PaperLib.SimpleGraph.separationProfile (rightCayley S) r ≤
      (Nat.card (germKernel G x) * (1+3*(2^L-1)) : ℕ) :=
  regularTreeMap_separationProfile_le (liftedForest_component_isTree _)
    (liftOrbitMapToTree_fibers hGen hL x hk) (liftOrbitMapToTree_edgeWalk hGen hL x)
    (component_ballBound (liftedForest_ballBound L) _) r

theorem liftOrbitMap_treeDecomposition {G : Subgroup V} {S : Set G} {L : ℕ}
    (hGen : Subgroup.closure S = ⊤) (hL : ∀ s ∈ S, BranchSumBound (s : V) L)
    (x : Cantor) (hk : Finite (germKernel G x)) :
    (rightCayley S).IsTreeDecompositionOfWidthLe
      (liftOrbitComponent (G := G) x).toSimpleGraph
      (fun b => liftOrbitMapToTree hGen hL x ⁻¹'
        (liftOrbitComponent (G := G) x).toSimpleGraph.metricBall b L)
      (Nat.card (germKernel G x) * (1+3*(2^L-1))-1) :=
  regularTreeMap_treeDecomposition (liftedForest_component_isTree _)
    (liftOrbitMapToTree_fibers hGen hL x hk) (liftOrbitMapToTree_edgeWalk hGen hL x)
    (component_ballBound (liftedForest_ballBound L) _)

/-- The Cayley graph in the library's opposite convention has the same
profile, by the explicit inversion graph isomorphism. -/
theorem liftOrbitMap_mulCayley_separationProfile_le {G : Subgroup V} {S : Set G} {L : ℕ}
    (hGen : Subgroup.closure S = ⊤) (hL : ∀ s ∈ S, BranchSumBound (s : V) L)
    (x : Cantor) (hk : Finite (germKernel G x)) (r : ℝ) :
    PaperLib.SimpleGraph.separationProfile (mulCayley S) r ≤
      (Nat.card (germKernel G x) * (1+3*(2^L-1)) : ℕ) := by
  rw [← PaperLib.SimpleGraph.separationProfile_eq_of_iso (rightCayleyInvIso S)]
  exact liftOrbitMap_separationProfile_le hGen hL x hk r

theorem exists_boundedSeparation_of_finite_germKernel {G : Subgroup V}
    (hG : G.FG) {x : Cantor} (hk : Finite (germKernel G x)) :
    ∃ S : Set G, S.Finite ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤ ∧
      ∃ L : ℕ, 0 < L ∧ ∀ r : ℝ,
        PaperLib.SimpleGraph.separationProfile (mulCayley S) r ≤
          (Nat.card (germKernel G x) * (1+3*(2^L-1)) : ℕ) := by
  obtain ⟨S,hfin,hsym,hgen,L,hpos,hL⟩ := exists_finite_symmetric_branchGenerators hG
  exact ⟨S,hfin,hsym,hgen,L,hpos,liftOrbitMap_mulCayley_separationProfile_le hgen hL x hk⟩

end Trichotomy
