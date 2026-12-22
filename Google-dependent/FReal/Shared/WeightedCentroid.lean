import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Combinatorics.SimpleGraph.DegreeDiameter

/-! Weighted centroids for arbitrary trees, with finite multiplicity given
by a finite source type. Minimize total distance, avoiding a separate finite
subtree-span construction. -/
namespace ThompsonLean
open Set SimpleGraph
open scoped BigOperators

/-- The vertices of a component after deleting a vertex, considered in the
original vertex type. -/
def puncturedComponent {A : Type*} (T : SimpleGraph A) (c : A)
    (C : (T.induce {z : A | z ≠ c}).ConnectedComponent) : Set A :=
  Subtype.val '' C.supp

theorem path_length_eq_dist_of_tree {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {u v : A} {p : T.Walk u v} (hp : p.IsPath) :
    p.length = T.dist u v := by
  rw [hT.uniquePath_eq_of_isPath hp,hT.uniquePath_length_eq_dist]

/-- Every component after deleting c contains a neighbor of c. -/
theorem puncturedComponent_exists_neighbor {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    (c : A) (C : (T.induce {z : A | z ≠ c}).ConnectedComponent) :
    ∃ a : A, a ∈ puncturedComponent T c C ∧ T.Adj c a := by
  classical
  obtain ⟨b,hb⟩ := C.nonempty_supp
  let p := hT.uniquePath c b.val
  have hp := hT.uniquePath_isPath c b.val
  have hn : ¬ p.Nil := Walk.not_nil_of_ne b.property.symm
  have hno : c ∉ p.tail.support := by
    have hh := hp.support_nodup
    rw [← Walk.cons_support_tail hn,List.nodup_cons] at hh
    exact hh.1
  have hsub : ∀ z ∈ p.tail.support, z ∈ {z : A | z ≠ c} := by
    intro z hz he
    exact hno (he ▸ hz)
  let a : {z : A | z ≠ c} := ⟨p.snd,hsub _ p.tail.start_mem_support⟩
  have ha : a ∈ C.supp := by
    have hr : (T.induce {z : A | z ≠ c}).Reachable a b := ⟨p.tail.induce _ hsub⟩
    rw [ConnectedComponent.mem_supp_iff] at hb ⊢
    exact (ConnectedComponent.sound hr).trans hb
  exact ⟨a.val,⟨a,ha,rfl⟩,p.adj_snd hn⟩

/-- A one-step move from c into its punctured component decreases the
distance to *every* vertex of that component by one. -/
theorem dist_decreases_in_puncturedComponent {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {c a b : A} {C : (T.induce {z : A | z ≠ c}).ConnectedComponent}
    (ha : a ∈ puncturedComponent T c C) (hb : b ∈ puncturedComponent T c C)
    (hca : T.Adj c a) : T.dist a b + 1 = T.dist c b := by
  classical
  obtain ⟨a',ha',rfl⟩ := ha
  obtain ⟨b',hb',rfl⟩ := hb
  obtain ⟨q⟩ := C.reachable_of_mem_supp ha' hb'
  let incl : T.induce {z : A | z ≠ c} →g T :=
    ⟨Subtype.val,fun h => h⟩
  let p := q.toPath.val.map incl
  have hp : p.IsPath := q.toPath.property.map Subtype.val_injective
  have hno : c ∉ p.support := by
    intro hh
    change c ∈ (q.toPath.val.map incl).support at hh
    rw [Walk.support_map] at hh
    obtain ⟨z,_,he⟩ := List.mem_map.mp hh
    exact z.property he
  have hcons : (p.cons hca).IsPath := by
    rw [Walk.isPath_def,Walk.support_cons,List.nodup_cons]
    exact ⟨hno,hp.support_nodup⟩
  have h₁ := path_length_eq_dist_of_tree hT hp
  have h₂ := path_length_eq_dist_of_tree hT hcons
  rw [Walk.length_cons,h₁] at h₂
  exact h₂

/-- A finite collection of points of a tree, repetitions allowed, has a
weighted centroid: every punctured component carries at most half the
multiplicity. -/
theorem exists_weighted_centroid {A F : Type*} [Fintype F] {T : SimpleGraph A}
    (hT : T.IsTree) (f : F → A) :
    ∃ c : A, ∀ C : (T.induce {z : A | z ≠ c}).ConnectedComponent,
      2 * ({i : F | f i ∈ puncturedComponent T c C} : Set F).ncard ≤ Fintype.card F := by
  classical
  let cost (c : A) := ∑ i : F, T.dist c (f i)
  let _ := hT.connected.nonempty
  have hex : ∃ n : ℕ, ∃ c : A, cost c = n := ⟨_,Classical.arbitrary A,rfl⟩
  obtain ⟨c,hc⟩ := Nat.find_spec hex
  have hmin (a : A) : cost c ≤ cost a := hc ▸ Nat.find_min' hex ⟨a,rfl⟩
  refine ⟨c,fun C => ?_⟩
  let P : Finset F := Finset.univ.filter fun i => f i ∈ puncturedComponent T c C
  have he : (↑P : Set F) = {i | f i ∈ puncturedComponent T c C} := by ext i; simp [P]
  rw [← he,Set.ncard_coe_finset]
  obtain ⟨a,ha,hca⟩ := puncturedComponent_exists_neighbor hT c C
  have hdecr (i : F) (hi : i ∈ P) : T.dist a (f i)+1 = T.dist c (f i) :=
    dist_decreases_in_puncturedComponent hT ha (Finset.mem_filter.mp hi).2 hca
  have hinc (i : F) : T.dist a (f i) ≤ T.dist c (f i)+1 := by
    have ht := hT.connected.dist_triangle (u := a) (v := c) (w := f i)
    rw [dist_eq_one_iff_adj.mpr hca.symm,add_comm] at ht
    exact ht
  have hsum : ∑ i : F, (T.dist a (f i) + if i ∈ P then 1 else 0) ≤
      ∑ i : F, (T.dist c (f i) + if i ∈ P then 0 else 1) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ P
    · simpa [hi] using (hdecr i hi).le
    · simpa [hi] using hinc i
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
  have h₁ : ∑ i : F, (if i ∈ P then 1 else 0 : ℕ) = P.card := by
    simp
  have h₂ : ∑ i : F, (if i ∈ P then 0 else 1 : ℕ) = Fintype.card F - P.card := by
    have hsum' : (∑ i : F, (if i ∈ P then 1 else 0 : ℕ)) +
        (∑ i : F, (if i ∈ P then 0 else 1 : ℕ)) = Fintype.card F := by
      rw [← Finset.sum_add_distrib]
      simp only [show ∀ i : F, (if i ∈ P then 1 else 0 : ℕ) +
          (if i ∈ P then 0 else 1) = 1 from fun i => by split <;> simp,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.cast_id]
    rw [h₁] at hsum'
    omega
  rw [h₁,h₂] at hsum
  change cost a + P.card ≤ cost c + (Fintype.card F-P.card) at hsum
  have hm := hmin a
  omega

/-- Metric balls of a tree induce preconnected subgraphs. -/
theorem tree_metricBall_preconnected {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    (c : A) (L : ℕ) : (T.induce (T.metricBall c L)).Preconnected := by
  have hr (v : T.metricBall c L) :
      (T.induce (T.metricBall c L)).Reachable ⟨c,T.self_mem_metricBall c L⟩ v := by
    let p := hT.uniquePath c v.val
    have hv : T.dist c v.val ≤ L := by
      have hh := v.property
      rw [mem_metricBall_iff,← (hT.connected c v.val).coe_dist_eq_edist,Nat.cast_le] at hh
      exact hh
    have hsub : ∀ z ∈ p.support, z ∈ T.metricBall c L := by
      intro z hz
      have ha := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
      rw [mem_metricBall_iff,← (hT.connected c z).coe_dist_eq_edist,Nat.cast_le]
      omega
    exact ⟨p.induce _ hsub⟩
  intro u v
  exact (hr u).symm.trans (hr v)

/-- An edge represented by a short walk between exterior points cannot
cross a deleted centroid. -/
theorem reachable_outside_center {A : Type*} {T : SimpleGraph A} (hT : T.IsTree)
    {c u v : A} {L : ℕ} (hu : u ∉ T.metricBall c L) (hv : v ∉ T.metricBall c L)
    (h : ∃ p : T.Walk u v, p.length ≤ L) :
    (T.induce {z : A | z ≠ c}).Reachable
      ⟨u,fun he => hu (he ▸ T.self_mem_metricBall c L)⟩
      ⟨v,fun he => hv (he ▸ T.self_mem_metricBall c L)⟩ := by
  obtain ⟨p,hp⟩ := h
  let q := hT.uniquePath u v
  have hlen : q.length ≤ L := (hT.uniquePath_length_eq_dist u v).le.trans ((T.dist_le p).trans hp)
  have hno : c ∉ q.support := by
    intro hc
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hc
    have he : q.length = T.dist u v := hT.uniquePath_length_eq_dist u v
    apply hu
    rw [mem_metricBall_iff,← (hT.connected c u).coe_dist_eq_edist,Nat.cast_le,dist_comm (G := T) (u := c) (v := u)]
    omega
  refine ⟨q.induce _ ?_⟩
  intro z hz
  change z ≠ c
  intro he
  exact hno (he ▸ hz)

end ThompsonLean
