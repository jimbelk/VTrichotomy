import FReal.Shared.WeightedCentroid
import PaperLib.Combinatorics.SimpleGraph.SeparationProfile.Defs
import PaperLib.Combinatorics.GraphMinor.Treewidth

/-! M8b: a finite-to-one Lipschitz map to a locally finite tree gives
uniformly bounded separation, and an explicit bounded-width tree decomposition. -/
namespace ThompsonLean
open Set SimpleGraph
open scoped BigOperators

def FibersBounded {A B : Type*} (f : A → B) (k : ℕ) : Prop :=
  ∀ b : B, ({a : A | f a = b} : Set A).Finite ∧
    ({a : A | f a = b} : Set A).ncard ≤ k

theorem finite_preimage_ncard_le {A B : Type*} {f : A → B} {k : ℕ}
    (hf : FibersBounded f k) {s : Set B} (hs : s.Finite) :
    (f ⁻¹' s).Finite ∧ (f ⁻¹' s).ncard ≤ s.ncard * k := by
  classical
  let _ : Fintype s := hs.fintype
  let fiber (b : s) := {a : A // f a = b.val}
  let _ (b : s) : Finite (fiber b) := (hf b.val).1.to_subtype
  let e : (f ⁻¹' s : Set A) ≃ Sigma fiber :=
    { toFun := fun a => ⟨⟨f a.val,a.property⟩,⟨a.val,rfl⟩⟩
      invFun := fun a => ⟨a.2.val,by change f a.2.val ∈ s; rw [a.2.property]; exact a.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨b,hb⟩,⟨a,ha⟩⟩ => by change f a = b at ha; subst b; rfl }
  let _ : Finite (f ⁻¹' s : Set A) := Finite.of_equiv _ e.symm
  refine ⟨Set.toFinite _,?_⟩
  change Nat.card (f ⁻¹' s : Set A) ≤ Nat.card s * k
  rw [Nat.card_congr e,Nat.card_sigma,Nat.card_eq_fintype_card]
  calc
    ∑ b : s, Nat.card (fiber b) ≤ ∑ _ : s, k :=
      Finset.sum_le_sum (fun b _ => (hf b.val).2)
    _ = _ := by simp

theorem fibersBounded_comp_injective {A B C : Type*} {f : B → C} {i : A → B}
    (hi : Function.Injective i) {k : ℕ} (hf : FibersBounded f k) :
    FibersBounded (f ∘ i) k := by
  intro c
  let j : {a : A // (f ∘ i) a = c} → {b : B // f b = c} :=
    fun a => ⟨i a.val,a.property⟩
  have hj : Function.Injective j := fun a b he => Subtype.ext (hi (congrArg Subtype.val he))
  let _ := (hf c).1.to_subtype
  let _ := Finite.of_injective j hj
  exact ⟨Set.toFinite _,(Nat.card_le_card_of_injective j hj).trans (hf c).2⟩

def EdgeWalkBound {A B : Type*} (Q : SimpleGraph A) (T : SimpleGraph B)
    (f : A → B) (L : ℕ) : Prop :=
  ∀ ⦃u v : A⦄, Q.Adj u v → ∃ p : T.Walk (f u) (f v), p.length ≤ L

def BallBound {B : Type*} (T : SimpleGraph B) (L N : ℕ) : Prop :=
  ∀ b : B, (T.metricBall b L).Finite ∧ (T.metricBall b L).ncard ≤ N

/-- All finite graphs admitting the stated regular map have a balanced
separator of size at most kN. No connectedness assumption on Q. -/
theorem regularTreeMap_exists_cutSet {A B : Type*} [Fintype A]
    {Q : SimpleGraph A} {T : SimpleGraph B} (hT : T.IsTree) {f : A → B}
    {L k N : ℕ} (hf : FibersBounded f k) (hwalk : EdgeWalkBound Q T f L)
    (hball : BallBound T L N) :
    ∃ S : Finset A, PaperLib.SimpleGraph.IsCutSet Q S ∧ S.card ≤ k * N := by
  classical
  obtain ⟨c,hc⟩ := exists_weighted_centroid hT f
  let S := Finset.univ.filter fun a => f a ∈ T.metricBall c L
  have hS : (↑S : Set A) = f ⁻¹' T.metricBall c L := by ext a; simp [S]
  refine ⟨S,?_,?_⟩
  · intro C
    let j : {a : A | a ∉ S} → {b : B | b ≠ c} :=
      fun a => ⟨f a.val,fun he => a.property (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,he ▸ T.self_mem_metricBall c L⟩)⟩
    have hej (a : {a : A | a ∉ S}) : f a.val ∉ T.metricBall c L :=
      fun h => a.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hreach {a b : {a : A | a ∉ S}}
        (p : (Q.induce {a : A | a ∉ S}).Walk a b) :
        (T.induce {b : B | b ≠ c}).Reachable (j a) (j b) := by
      induction p with
      | nil => exact Reachable.rfl
      | @cons a d b ha p ih =>
        exact (reachable_outside_center hT (hej a) (hej d) (hwalk ha)).trans ih
    obtain ⟨a,ha⟩ := C.nonempty_supp
    let D := (T.induce {b : B | b ≠ c}).connectedComponentMk (j a)
    let e : C.supp → {i : A | f i ∈ puncturedComponent T c D} := fun b =>
      ⟨b.val.val,⟨j b.val,by
        rw [ConnectedComponent.mem_supp_iff]
        exact (ConnectedComponent.sound (hreach (C.reachable_of_mem_supp ha b.property).some)).symm,
        rfl⟩⟩
    have he : Function.Injective e := fun a b h =>
      Subtype.ext (Subtype.ext (show a.val.val = b.val.val from congrArg (fun z : {i : A | f i ∈ puncturedComponent T c D} => z.val) h))
    have hle := Nat.card_le_card_of_injective e he
    have ht := hc D
    change 2 * Nat.card {i : A | f i ∈ puncturedComponent T c D} ≤ _ at ht
    omega
  · rw [← Set.ncard_coe_finset,hS]
    exact ((finite_preimage_ncard_le hf (hball c).1).2.trans
      (Nat.mul_le_mul_right k (hball c).2)).trans_eq (Nat.mul_comm N k)

theorem regularTreeMap_separationProfile_le {A B : Type*} {Q : SimpleGraph A}
    {T : SimpleGraph B} (hT : T.IsTree) {f : A → B}
    {L k N : ℕ} (hf : FibersBounded f k) (hwalk : EdgeWalkBound Q T f L)
    (hball : BallBound T L N) (r : ℝ) :
    PaperLib.SimpleGraph.separationProfile Q r ≤ (k * N : ℕ) := by
  classical
  by_cases hr : r < 1
  · rw [PaperLib.SimpleGraph.separationProfile_of_lt_one Q hr]
    positivity
  rw [PaperLib.SimpleGraph.separationProfile_of_one_le Q (le_of_not_gt hr)]
  by_cases he : {x : ℝ | ∃ (H : Q.Subgraph) (_ : Fintype H.verts),
      (Fintype.card H.verts : ℝ) ≤ r ∧ x = (PaperLib.SimpleGraph.cutNumber H.coe : ℝ)}.Nonempty
  · apply csSup_le he
    rintro x ⟨H,hF,_,rfl⟩
    let _ := hF
    obtain ⟨S,hS,hcard⟩ := regularTreeMap_exists_cutSet hT
      (fibersBounded_comp_injective (i := (Subtype.val : H.verts → A)) Subtype.val_injective hf)
      (Q := H.coe) (fun _ _ h => hwalk (H.adj_sub h)) hball
    exact_mod_cast (PaperLib.SimpleGraph.cutNumber_le_of_isCutSet hS).trans hcard
  · rw [Set.not_nonempty_iff_eq_empty.mp he,Real.sSup_empty]
    positivity

/-- Direct bounded-width tree decomposition, without invoking the
Benjamini–Schramm–Timár separation-to-treewidth theorem. -/
theorem regularTreeMap_treeDecomposition {A B : Type*} {Q : SimpleGraph A}
    {T : SimpleGraph B} (hT : T.IsTree) {f : A → B}
    {L k N : ℕ} (hf : FibersBounded f k) (hwalk : EdgeWalkBound Q T f L)
    (hball : BallBound T L N) :
    Q.IsTreeDecompositionOfWidthLe T (fun b => f ⁻¹' T.metricBall b L) (k*N-1) := by
  refine ⟨⟨hT,?_,?_,?_⟩,?_⟩
  · ext a
    simp only [mem_iUnion,mem_univ,iff_true]
    exact ⟨f a,T.self_mem_metricBall (f a) L⟩
  · intro u v huv
    exact ⟨f u,T.self_mem_metricBall (f u) L,
      mem_metricBall_iff_exists_walk.mpr (hwalk huv)⟩
  · intro a
    have he : {t : B | a ∈ f ⁻¹' T.metricBall t L} = T.metricBall (f a) L := by
      ext t
      simp only [mem_ofPred_eq,mem_preimage,mem_metricBall_iff]
      rw [edist_comm]
    rw [he]
    exact tree_metricBall_preconnected hT (f a) L
  · intro b
    obtain ⟨hfin,hcard⟩ := finite_preimage_ncard_le hf (hball b).1
    refine ⟨hfin,hcard.trans ?_⟩
    have hle := Nat.mul_le_mul_right k (hball b).2
    rw [Nat.mul_comm N k] at hle
    omega

end ThompsonLean
