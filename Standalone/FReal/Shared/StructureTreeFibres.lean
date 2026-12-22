import FReal.Shared.NestedEndCuts
import Mathlib.Order.KonigLemma

/-! M8d: properness of the structure tree, using bounded cut boundaries
and compactness of pairs of finite geodesic segments. -/
namespace SimpleGraph
open Set
universe u
variable {V : Type u} {G : SimpleGraph V}

theorem dist_split_of_geodesic_support (hc : G.Connected) {a b z : V}
    (p : G.Walk a b) (hp : p.length = G.dist a b) (hz : z ∈ p.support) :
    G.dist a z + G.dist z b = G.dist a b := by
  classical
  have h1 := G.dist_le (p.takeUntil z hz)
  have h2 := G.dist_le (p.dropUntil z hz)
  have h3 := congrArg Walk.length (p.take_spec hz)
  rw [Walk.length_append,hp] at h3
  have ht : G.dist a b ≤ G.dist a z + G.dist z b := hc.dist_triangle
  omega

theorem geodesic_dist_indices (hc : G.Connected) {a b : V} (p : G.Walk a b)
    (hp : p.length = G.dist a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j-i := by
  apply le_antisymm
  · have htake : ((p.drop i).take (j-i)).length ≤ j-i :=
      (Walk.take_length _ _).trans_le (min_le_left _ _)
    have heq : (p.drop i).getVert (j-i) = p.getVert j := by
      rw [p.drop_getVert i (j-i),Nat.add_sub_of_le hij]
    let q : G.Walk (p.getVert i) (p.getVert j) := ((p.drop i).take (j-i)).copy rfl heq
    exact (G.dist_le q).trans (by rw [Walk.length_copy]; exact htake)
  · have h1 := (ThompsonLean.geodesic_dist_getVert hc p hp (hij.trans hj)).1
    have h2 := (ThompsonLean.geodesic_dist_getVert hc p hp hj).2
    have ht1 : G.dist a b ≤ G.dist a (p.getVert i) + G.dist (p.getVert i) b := hc.dist_triangle
    have ht2 : G.dist (p.getVert i) b ≤ G.dist (p.getVert i) (p.getVert j) +
      G.dist (p.getVert j) b := hc.dist_triangle
    omega

def NearSide (G : SimpleGraph V) (L : ℕ) (A : Set V) (x : V) : Prop :=
  ∃ y ∈ A, G.dist x y ≤ L

noncomputable def NestedCuts.coarseFiber (G : SimpleGraph V) (S : NestedCuts V)
    (O : S.TreeVertex) (L : ℕ) : Set V :=
  {x | ∀ A ∈ O.orient, NearSide G L A x}

/-- If both endpoints of a geodesic are near a side, every point on it
is uniformly near that side, with a bound depending only on the boundary
diameter and the endpoint distance. -/
theorem nearSide_of_geodesic_interval (hc : G.Connected) {A : Set V}
    {L D : ℕ} (hD : ∀ a b, (a,b) ∈ ThompsonLean.orientedCut G A →
      ∀ z ∈ ThompsonLean.cutBoundary G A, G.dist a z ≤ D)
    {x y z : V} (hz : G.dist x z + G.dist z y = G.dist x y)
    (hx : NearSide G L A x) (hy : NearSide G L A y) :
    NearSide G (D+4*L) A z := by
  classical
  by_cases hza : z ∈ A
  · exact ⟨z,hza,by simp⟩
  obtain ⟨x',hx'A,hxx'⟩ := hx
  obtain ⟨y',hy'A,hyy'⟩ := hy
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x' z
  obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist y' z
  obtain ⟨a,b,ha,_,hab⟩ := ThompsonLean.walk_crosses_orientedCut p hx'A hza
  obtain ⟨c,d,hc',_,hcd⟩ := ThompsonLean.walk_crosses_orientedCut q hy'A hza
  have h1 := dist_split_of_geodesic_support hc p hp ha
  have h2 := dist_split_of_geodesic_support hc q hq hc'
  have hac := hD a b hab c (ThompsonLean.cutBoundary_fst_mem hcd)
  have h3 : G.dist x y ≤ G.dist x x' + G.dist x' y := hc.dist_triangle
  have h4 : G.dist x' y ≤ G.dist x' a + G.dist a y := hc.dist_triangle
  have h5 : G.dist a y ≤ G.dist a c + G.dist c y := hc.dist_triangle
  have h6 : G.dist c y ≤ G.dist c y' + G.dist y' y := hc.dist_triangle
  have h7 : G.dist x' z ≤ G.dist x' x + G.dist x z := hc.dist_triangle
  have h8 : G.dist y' z ≤ G.dist y' y + G.dist y z := hc.dist_triangle
  rw [G.dist_comm (u := c) (v := y'),G.dist_comm (u := y') (v := y)] at h6
  rw [G.dist_comm (u := x') (v := x)] at h7
  rw [G.dist_comm (u := y') (v := y),G.dist_comm (u := y) (v := z)] at h8
  refine ⟨a,hab.2.1,?_⟩
  rw [G.dist_comm (u := z) (v := a)]
  omega

/-- A ball witnessing three branches is near every chosen side. -/
theorem NestedCuts.coarseFiber_nonempty_of_three_branch {S : NestedCuts V} {O : S.TreeVertex}
    (L : ℕ) {x u v : V} {A B : Set V} (hA : A ∈ S.minimalCuts O)
    (hB : B ∈ S.minimalCuts O) (hne : A ≠ B)
    (hu : u ∈ Aᶜ) (hv : v ∈ Bᶜ)
    (hxu : G.dist x u ≤ L) (hxv : G.dist x v ≤ L) :
    (S.coarseFiber G O L).Nonempty := by
  classical
  refine ⟨x,?_⟩
  intro C hC
  have hsub {P : Set V} (hP : P ∈ S.minimalCuts O) {z : V}
      (hzP : z ∈ Pᶜ) (hzC : z ∈ Cᶜ) : Cᶜ ⊆ Pᶜ := by
    rcases not_cutCrosses_iff_subset.mp (S.nested P (O.sub hP.1) C (O.sub hC)) with h | h | h | h
    · exact (O.not_mem_compl hC (O.upward P hP.1 Cᶜ (S.compl_mem C (O.sub hC)) h)).elim
    · exact compl_subset_compl.mpr h
    · exact (hP.2 C hC h) ▸ Subset.rfl
    · exact (hzC (h hzP)).elim
  by_cases huC : u ∈ C
  · exact ⟨u,huC,hxu⟩
  by_cases hvC : v ∈ C
  · exact ⟨v,hvC,hxv⟩
  exact False.elim (Set.disjoint_left.mp (S.disjoint_compl_of_mem_minimalCuts hA hB hne)
    (hsub hA hu huC huC) (hsub hB hv hvC huC))

theorem NestedCuts.coarseFiber_nonempty {G : SimpleGraph V} [G.LocallyFinite] [DecidableEq V]
    (hc : G.Connected) {L k : ℕ} (hrad : UniformBondRadius G k L)
    (S : NestedCuts V) (hbond : ∀ A ∈ S.cuts, G.IsBond A)
    (hcard : ∀ A ∈ S.cuts, (G.paEdgeBdy A).ncard ≤ k) (O : S.TreeVertex) :
    (S.coarseFiber G O L).Nonempty := by
  classical
  by_cases h : ∃ x, O = S.principalVertex x
  · obtain ⟨x,rfl⟩ := h
    exact ⟨x,fun A hA => ⟨x,hA.2,by simp⟩⟩
  · push Not at h
    obtain ⟨x,A,B,C,hA,hB,hC,hab,_,_,⟨u,hu,hua⟩,⟨v,hv,hvb⟩,_⟩ :=
      m8_emptyVertex_three_branch_witness hc hrad S hbond hcard O h
    exact S.coarseFiber_nonempty_of_three_branch L hA hB hab hua hvb
      ((mem_paBallFinset_iff_dist hc).mp hu) ((mem_paBallFinset_iff_dist hc).mp hv)


section Action
variable {Γ : Type*} [Group Γ] [MulAction Γ V] [G.IsIsometricAction Γ]
variable {S : NestedCuts V}
variable (hinv : ∀ (g : Γ) {A : Set V}, A ∈ S.cuts → (g • ·) '' A ∈ S.cuts)

theorem NearSide.smul {A : Set V} {x : V} {L : ℕ} (h : NearSide G L A x) (g : Γ) :
    NearSide G L ((g • ·) '' A) (g • x) := by
  obtain ⟨y,hy,hd⟩ := h
  exact ⟨g • y,⟨y,hy,rfl⟩,by rwa [dist_smul]⟩

theorem NestedCuts.coarseFiber_smul {O : S.TreeVertex} {L : ℕ} {x : V}
    (hx : x ∈ S.coarseFiber G O L) (g : Γ) :
    g • x ∈ S.coarseFiber G (@SMul.smul Γ S.TreeVertex (S.treeVertexAction hinv).toSMul g O) L := by
  intro B hB
  change B ∈ ((g • ·) '' ·) '' O.orient at hB
  obtain ⟨A,hA,rfl⟩ := hB
  exact (hx A hA).smul g

end Action

/-- Finite centered pairs of ray segments with opposite points at distance
twice their radius, and with no pair far on opposite sides of a cut. -/
def TwinSegment (G : SimpleGraph V) (S : NestedCuts V) (r : V) (L n : ℕ) :=
  {f : Fin (n+1) → V × V //
    (∀ i, G.dist r (f i).1 = i.val ∧ G.dist r (f i).2 = i.val) ∧
    (∀ i j, i.val+1 = j.val → G.Adj (f i).1 (f j).1 ∧ G.Adj (f i).2 (f j).2) ∧
    (∀ i, G.dist (f i).1 (f i).2 = 2*i.val) ∧
    (∀ i A, A ∈ S.cuts →
      (NearSide G L A (f i).1 ∧ NearSide G L A (f i).2) ∨
      (NearSide G L Aᶜ (f i).1 ∧ NearSide G L Aᶜ (f i).2))}

theorem TwinSegment.finite [G.LocallyFinite] [DecidableEq V] (hc : G.Connected)
    (S : NestedCuts V) (r : V) (L n : ℕ) :
    Finite (TwinSegment G S r L n) := by
  let B := paBallFinset G n r
  let f : TwinSegment G S r L n → (Fin (n+1) → B × B) := fun p i =>
    (⟨(p.val i).1,(mem_paBallFinset_iff_dist hc).mpr ((p.property.1 i).1.trans_le (by omega))⟩,
     ⟨(p.val i).2,(mem_paBallFinset_iff_dist hc).mpr ((p.property.1 i).2.trans_le (by omega))⟩)
  apply Finite.of_injective f
  intro p q he
  apply Subtype.ext
  funext i
  exact Prod.ext (congrArg (fun z => (z i).1.val) he) (congrArg (fun z => (z i).2.val) he)

def TwinSegment.restrict {S : NestedCuts V} {r : V} {L i j : ℕ}
    (hij : i ≤ j) (p : TwinSegment G S r L j) : TwinSegment G S r L i :=
  ⟨fun k => p.val ⟨k.val,by omega⟩,
    fun k => p.property.1 _,
    fun k l h => p.property.2.1 _ _ h,
    fun k => p.property.2.2.1 _,
    fun k A hA => p.property.2.2.2 _ A hA⟩

/-- Kőnig's lemma: arbitrarily long centered twins yield two rays
with all of the finite constraints. -/
theorem exists_rays_of_twinSegments [G.LocallyFinite] [DecidableEq V] (hc : G.Connected)
    (S : NestedCuts V) (r : V) (L : ℕ) (h : ∀ n, Nonempty (TwinSegment G S r L n)) :
    ∃ p q : G.Ray,
      (∀ i, G.dist r (p.val i) = i ∧ G.dist r (q.val i) = i) ∧
      (∀ i, G.dist (p.val i) (q.val i) = 2*i) ∧
      (∀ i A, A ∈ S.cuts →
        (NearSide G L A (p.val i) ∧ NearSide G L A (q.val i)) ∨
        (NearSide G L Aᶜ (p.val i) ∧ NearSide G L Aᶜ (q.val i))) := by
  classical
  let _ : ∀ n, Finite (TwinSegment G S r L n) := fun n => TwinSegment.finite hc S r L n
  let _ : ∀ n, Nonempty (TwinSegment G S r L n) := h
  obtain ⟨f,hf⟩ := exists_seq_forall_proj_of_forall_finite
    (α := fun n => TwinSegment G S r L n) (fun hij p => TwinSegment.restrict hij p)
    (by intro i p; exact Subtype.ext rfl) (by intro i j k hij hjk p; exact Subtype.ext rfl)
    (fun _ _ => Set.toFinite _)
  let pair : ℕ → V × V := fun i => (f i).val ⟨i,by omega⟩
  have he (i j : ℕ) (hij : i ≤ j) : pair i = (f j).val ⟨i,by omega⟩ := by
    exact (congrArg (fun z : TwinSegment G S r L i => z.val ⟨i,by omega⟩) (hf hij)).symm
  have hd (i : ℕ) : G.dist r (pair i).1 = i ∧ G.dist r (pair i).2 = i :=
    (f i).property.1 _
  have hadj (i : ℕ) : G.Adj (pair i).1 (pair (i+1)).1 ∧
      G.Adj (pair i).2 (pair (i+1)).2 := by
    rw [he i (i+1) (by omega)]
    exact (f (i+1)).property.2.1 _ _ rfl
  let p : G.Ray := ⟨fun i => (pair i).1,
    fun i j heq => (hd i).1.symm.trans ((congrArg (G.dist r) heq).trans (hd j).1),
    fun i => (hadj i).1⟩
  let q : G.Ray := ⟨fun i => (pair i).2,
    fun i j heq => (hd i).2.symm.trans ((congrArg (G.dist r) heq).trans (hd j).2),
    fun i => (hadj i).2⟩
  exact ⟨p,q,hd,fun i => (f i).property.2.2.1 _,fun i A hA => (f i).property.2.2.2 _ A hA⟩

/-- Radial pairs with opposite points far apart cannot represent the same
end in a graph with a sphere bottleneck bound. -/
theorem rays_distinct_ends_of_sphere_bottleneck [G.LocallyFinite] [DecidableEq V]
    (hc : G.Connected) {r : V} (R : ℕ)
    (hR : ∀ u v : V, (hd : G.dist r u = G.dist r v) →
       (G.induce {z : V | G.dist r u ≤ G.dist r z}).Reachable
        ⟨u,by simp⟩ ⟨v,by exact hd.le⟩ → G.dist u v ≤ R)
    (p q : G.Ray)
    (hd : ∀ i, G.dist r (p.val i) = i ∧ G.dist r (q.val i) = i)
    (hop : ∀ i, G.dist (p.val i) (q.val i) = 2*i) :
    p.toEnd ≠ q.toEnd := by
  classical
  let n := R+1
  let K : Set V := {z | G.dist r z < n}
  have hK : K.Finite := (paBallFinset G n r).finite_toSet.subset
    (fun x hx => (mem_paBallFinset_iff_dist hc).mpr (Nat.le_of_lt hx))
  have hmem (t : G.Ray) (ht : ∀ i, G.dist r (t.val i) = i) :
      t.val n ∈ t.endComponent hK := by
    have hnot (i : ℕ) (hi : n ≤ i) : t.val i ∉ K := by
      change ¬ G.dist r (t.val i) < n
      rw [ht]; omega
    let C := G.componentComplMk (hnot n le_rfl)
    have htail : ∀ i (hi : n ≤ i), t.val i ∈ C := by
      intro i hi
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
      induction d with
      | zero => exact ⟨hnot _ (by omega),rfl⟩
      | succ d ih =>
        exact ComponentCompl.mem_of_adj _ _ (ih (by omega)) (hnot _ (by omega)) (t.adj (n+d))
    have he := (t.endComponent_eq_iff hK).mpr ⟨n,htail⟩
    exact he.symm ▸ G.componentComplMk_mem (hnot n le_rfl)
  intro he
  have heq := (GraphEnd.eq_iff_endComponent_eq.mp he) hK
  have hp := hmem p (fun i => (hd i).1)
  have hq := hmem q (fun i => (hd i).2)
  have hreach := ConnectedComponent.exact (hp.2.trans (heq.trans hq.2.symm))
  have hsets : Kᶜ = {z : V | G.dist r (p.val n) ≤ G.dist r z} := by
    ext z; simp [K,(hd n).1,not_lt]
  have hb := hR (p.val n) (q.val n) ((hd n).1.trans (hd n).2.symm)
    (hreach.map (SimpleGraph.induceHom SimpleGraph.Hom.id hsets.le))
  rw [hop] at hb
  omega


theorem far_from_side_of_far_from_boundary (hc : G.Connected) {A : Set V} {r x : V}
    {M L : ℕ} (hM : ∀ a ∈ ThompsonLean.cutBoundary G A, G.dist r a ≤ M)
    (hx : x ∉ A) (hd : M+L < G.dist r x) : ¬ NearSide G L A x := by
  rintro ⟨y,hy,hyx⟩
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist y x
  obtain ⟨a,b,ha,_,hab⟩ := ThompsonLean.walk_crosses_orientedCut p hy hx
  have h1 := hM a (ThompsonLean.cutBoundary_fst_mem hab)
  have h2 := ThompsonLean.dist_end_le_walk_length_of_mem_support p ha
  have h3 : G.dist r x ≤ G.dist r a + G.dist a x := hc.dist_triangle
  rw [hp,G.dist_comm (u := y) (v := x)] at h2
  omega

theorem rays_same_side_of_twin_condition (hc : G.Connected) {r : V} {L : ℕ}
    (p q : G.Ray) (hd : ∀ i, G.dist r (p.val i) = i ∧ G.dist r (q.val i) = i)
    {A : Set V} (hA : G.IsBond A)
    (ht : ∀ i,
      (NearSide G L A (p.val i) ∧ NearSide G L A (q.val i)) ∨
      (NearSide G L Aᶜ (p.val i) ∧ NearSide G L Aᶜ (q.val i))) :
    endInCut G A hA.2.2.1 p.toEnd ↔ endInCut G A hA.2.2.1 q.toEnd := by
  classical
  have haux (p q : G.Ray) (hd : ∀ i, G.dist r (p.val i) = i ∧ G.dist r (q.val i) = i)
      (ht : ∀ i, (NearSide G L A (p.val i) ∧ NearSide G L A (q.val i)) ∨
        (NearSide G L Aᶜ (p.val i) ∧ NearSide G L Aᶜ (q.val i))) :
      endInCut G A hA.2.2.1 p.toEnd → endInCut G A hA.2.2.1 q.toEnd := by
    intro hp
    by_contra hq
    have hqc := (endInCut_compl hA.2.2.1 q.toEnd).mpr hq
    obtain ⟨N,hN⟩ := hp
    obtain ⟨M,hM⟩ := hqc
    obtain ⟨D,hD⟩ := ((ThompsonLean.finite_cutBoundary hA.orientedCut_data.2.1).image (G.dist r)).bddAbove
    obtain ⟨E,hE⟩ := ((ThompsonLean.finite_cutBoundary hA.compl.orientedCut_data.2.1).image (G.dist r)).bddAbove
    let i := max (max N M) (max D E + L + 1)
    have h1 := hN i (by dsimp [i]; omega)
    have h2 := hM i (by dsimp [i]; omega)
    have hfarA : ¬ NearSide G L A (q.val i) :=
      far_from_side_of_far_from_boundary hc (fun z hz => hD ⟨z,hz,rfl⟩) h2 (by rw [(hd i).2]; dsimp [i]; omega)
    have hfarAc : ¬ NearSide G L Aᶜ (p.val i) :=
      far_from_side_of_far_from_boundary hc (fun z hz => hE ⟨z,hz,rfl⟩) (by exact fun h => h h1)
        (by rw [(hd i).1]; dsimp [i]; omega)
    exact (ht i).elim (fun h => hfarA h.2) (fun h => hfarAc h.1)
  exact ⟨haux p q hd ht,haux q p (fun i => (hd i).symm)
    (fun i => (ht i).imp And.symm And.symm)⟩

section Properness
variable [G.LocallyFinite] [DecidableEq V]
variable {Γ : Type*} [Group Γ] [MulAction Γ V] [G.IsIsometricAction Γ]
variable {S : NestedCuts V}
variable (hinv : ∀ (g : Γ) {A : Set V}, A ∈ S.cuts → (g • ·) '' A ∈ S.cuts)

include hinv
theorem exists_twinSegments_of_infinite_coarseFiber (hc : G.Connected) (r : V)
    (htrans : ∀ x : V, ∃ g : Γ, g • x = r)
    {k L : ℕ} (hrad : UniformBondRadius G k L) (hbond : ∀ A ∈ S.cuts, G.IsBond A)
    (hcard : ∀ A ∈ S.cuts, (G.paEdgeBdy A).ncard ≤ k)
    {O : S.TreeVertex} (hO : (S.coarseFiber G O L).Infinite) (n : ℕ) :
    Nonempty (TwinSegment G S r (L+4*L) n) := by
  classical
  let _ : MulAction Γ S.TreeVertex := S.treeVertexAction hinv
  obtain ⟨x,hx⟩ := hO.nonempty
  have hne : ¬ S.coarseFiber G O L ⊆ (↑(paBallFinset G (2*n) x) : Set V) :=
    fun h => hO ((paBallFinset G (2*n) x).finite_toSet.subset h)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hne
  have hyfar : 2*n < G.dist x y := by
    by_contra hn
    exact hy' ((mem_paBallFinset_iff_dist hc).mpr (Nat.le_of_not_gt hn))
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x y
  obtain ⟨g,hg⟩ := htrans (p.getVert n)
  let f : Fin (n+1) → V × V := fun i =>
    (g • p.getVert (n+i.val),g • p.getVert (n-i.val))
  refine ⟨⟨f,?_,?_,?_,?_⟩⟩
  · intro i
    change G.dist r (g • p.getVert (n+i.val)) = i.val ∧ G.dist r (g • p.getVert (n-i.val)) = i.val
    rw [← hg,dist_smul,dist_smul,G.dist_comm (u := p.getVert n) (v := p.getVert (n-i.val))]
    constructor
    · rw [geodesic_dist_indices hc p hp (by omega) (by omega)]
      omega
    · rw [geodesic_dist_indices hc p hp (by omega) (by omega)]
      omega
  · intro i j hij
    change G.Adj (g • p.getVert (n+i.val)) (g • p.getVert (n+j.val)) ∧
      G.Adj (g • p.getVert (n-i.val)) (g • p.getVert (n-j.val))
    rw [IsIsometricAction.adj_smul_iff g,IsIsometricAction.adj_smul_iff g]
    constructor
    · have h : n+j.val = n+i.val+1 := by omega
      rw [h]; exact p.adj_getVert_succ (by omega)
    · have h : n-i.val = n-j.val+1 := by omega
      rw [h]; exact (p.adj_getVert_succ (by omega)).symm
  · intro i
    change G.dist (g • p.getVert (n+i.val)) (g • p.getVert (n-i.val)) = 2*i.val
    rw [dist_smul,G.dist_comm (u := p.getVert (n+i.val)) (v := p.getVert (n-i.val)),
      geodesic_dist_indices hc p hp (by omega) (by omega)]
    omega
  · intro i A hA
    have hxg := S.coarseFiber_smul hinv hx g
    have hyg := S.coarseFiber_smul hinv hy g
    have hnear (B : Set V) (hB : B ∈ (g • O).orient) (j : ℕ) (hj : j ≤ p.length) :
        NearSide G (L+4*L) B (g • p.getVert j) := by
      have hh := ThompsonLean.geodesic_dist_getVert hc p hp hj
      have he : G.dist (g • x) (g • p.getVert j) +
          G.dist (g • p.getVert j) (g • y) = G.dist (g • x) (g • y) := by
        simp only [dist_smul,hh.1,hh.2]; omega
      exact nearSide_of_geodesic_interval hc
        (hrad B (hbond B ((g • O).sub hB)) (hcard B ((g • O).sub hB))) he
        (hxg B hB) (hyg B hB)
    by_cases h : A ∈ (g • O).orient
    · exact Or.inl ⟨hnear A h _ (by omega),hnear A h _ (by omega)⟩
    · have hAc : Aᶜ ∈ (g • O).orient := Classical.not_not.mp (mt ((g • O).dichot A hA).mpr h)
      exact Or.inr ⟨hnear Aᶜ hAc _ (by omega),hnear Aᶜ hAc _ (by omega)⟩

/-- All coarse fibres of the invariant end-separating system are finite. -/
theorem NestedCuts.coarseFiber_finite_of_separates_ends (hc : G.Connected) (r : V)
    (htrans : ∀ x : V, ∃ g : Γ, g • x = r)
    (R : ℕ) (hR : ∀ u v : V, (hd : G.dist r u = G.dist r v) →
       (G.induce {z : V | G.dist r u ≤ G.dist r z}).Reachable
        ⟨u,by simp⟩ ⟨v,by exact hd.le⟩ → G.dist u v ≤ R)
    {k L : ℕ} (hrad : UniformBondRadius G k L) (hbond : ∀ A ∈ S.cuts, G.IsBond A)
    (hcard : ∀ A ∈ S.cuts, (G.paEdgeBdy A).ncard ≤ k)
    (hsep : ∀ ω₁ ω₂ : G.GraphEnd, ω₁ ≠ ω₂ → ∃ A, ∃ hA : A ∈ S.cuts,
          ¬ (endInCut G A (hbond A hA).2.2.1 ω₁ ↔ endInCut G A (hbond A hA).2.2.1 ω₂))
    (O : S.TreeVertex) : (S.coarseFiber G O L).Finite := by
  by_contra h
  obtain ⟨p,q,hd,hop,ht⟩ := exists_rays_of_twinSegments hc S r (L+4*L)
    (exists_twinSegments_of_infinite_coarseFiber hinv hc r htrans hrad hbond hcard h)
  have hne := rays_distinct_ends_of_sphere_bottleneck hc R hR p q hd hop
  obtain ⟨A,hA,hsepA⟩ := hsep _ _ hne
  exact hsepA (rays_same_side_of_twin_condition hc p q hd (hbond A hA)
    (fun i => ht i A hA))

end Properness

end SimpleGraph
