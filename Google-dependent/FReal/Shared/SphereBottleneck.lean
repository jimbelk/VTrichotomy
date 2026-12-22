import FReal.Shared.ConnectedCuts
import PaperLib.Combinatorics.SimpleGraph.TreeQuasiIsometry

/-! M8c: uniform diameter of sphere clusters, via bounded tight cuts.
This bypasses the general bounded-separation to strong-treewidth theorem. -/
namespace ThompsonLean
open Set SimpleGraph

theorem dist_start_le_walk_length_of_mem_support {A : Type*} {Q : SimpleGraph A}
    {a b z : A} (p : Q.Walk a b) (hz : z ∈ p.support) :
    Q.dist a z ≤ p.length := by
  classical
  exact (Q.dist_le (p.takeUntil z hz)).trans (p.length_takeUntil_le_length hz)

theorem dist_end_le_walk_length_of_mem_support {A : Type*} {Q : SimpleGraph A}
    {a b z : A} (p : Q.Walk a b) (hz : z ∈ p.support) :
    Q.dist z b ≤ p.length := by
  classical
  exact (Q.dist_le (p.dropUntil z hz)).trans (p.length_dropUntil_le_length hz)

theorem geodesic_dist_getVert {A : Type*} {Q : SimpleGraph A} (hQ : Q.Connected)
    {r u : A} (p : Q.Walk r u) (hp : p.length = Q.dist r u) {i : ℕ} (hi : i ≤ p.length) :
    Q.dist r (p.getVert i) = i ∧ Q.dist (p.getVert i) u = p.length-i := by
  have ha := Q.dist_le (p.take i)
  have hb := Q.dist_le (p.drop i)
  rw [Walk.take_length,min_eq_left hi] at ha
  rw [Walk.drop_length] at hb
  have ht := hQ.dist_triangle (u := r) (v := p.getVert i) (w := u)
  omega

/-- A walk between different sides contains a crossing edge even when
the orientation of the start and end is not specified. -/
theorem walk_crosses_cut_of_diff {A : Type*} {Q : SimpleGraph A} {U : Set A}
    {a b : A} (p : Q.Walk a b) (hdiff : ¬ (a ∈ U ↔ b ∈ U)) :
    ∃ c d : A, c ∈ p.support ∧ d ∈ p.support ∧ (c,d) ∈ orientedCut Q U := by
  classical
  by_cases ha : a ∈ U
  · exact walk_crosses_orientedCut p ha (fun hb => hdiff ⟨fun _ => hb,fun _ => ha⟩)
  · have hb : b ∈ U := by by_contra hn; exact hdiff ⟨fun h => False.elim (ha h),fun h => False.elim (hn h)⟩
    obtain ⟨c,d,hc,hd,he⟩ := walk_crosses_orientedCut p.reverse hb ha
    exact ⟨c,d,by simpa using hc,by simpa using hd,he⟩

theorem cutBoundary_fst_mem {A : Type*} {Q : SimpleGraph A} {U : Set A} {a b : A}
    (h : (a,b) ∈ orientedCut Q U) : a ∈ cutBoundary Q U :=
  Or.inl ⟨(a,b),h,rfl⟩

/-- If the ends of a geodesic are on the same side of a cut whose
boundary lies in one distance interval, every opposite-side vertex
of the geodesic has its distance in that interval. -/
theorem geodesic_opposite_dist_interval {A : Type*} {Q : SimpleGraph A}
    (hQ : Q.Connected) {U : Set A} {r u : A} (p : Q.Walk r u)
    (hp : p.length = Q.dist r u) (hend : r ∈ U ↔ u ∈ U)
    {lo hi i : ℕ} (hi' : i ≤ p.length)
    (hinterval : ∀ a ∈ cutBoundary Q U, lo ≤ Q.dist r a ∧ Q.dist r a ≤ hi)
    (hdiff : ¬ (r ∈ U ↔ p.getVert i ∈ U)) : lo ≤ i ∧ i ≤ hi := by
  obtain ⟨a,b,ha,_,hab⟩ := walk_crosses_cut_of_diff (p.take i) hdiff
  obtain ⟨c,d,hc,_,hcd⟩ := walk_crosses_cut_of_diff (p.drop i)
    (fun h => hdiff (hend.trans h.symm))
  have h₁ := (hinterval a (cutBoundary_fst_mem hab)).1
  have h₂ := (hinterval c (cutBoundary_fst_mem hcd)).2
  have ha' := dist_start_le_walk_length_of_mem_support (p.take i) ha
  have hc' := dist_end_le_walk_length_of_mem_support (p.drop i) hc
  rw [Walk.take_length,min_eq_left hi'] at ha'
  rw [Walk.drop_length] at hc'
  have ht := hQ.dist_triangle (u := r) (v := c) (w := u)
  omega

/-- Sphere-cluster diameter bound for a connected vertex-transitive
bounded-degree graph admitting the regular map to a tree. -/
theorem regularTreeMap_sphere_bottleneck {A B : Type*} {Q : SimpleGraph A} [Q.LocallyFinite]
    (hQ : Q.Connected) (r : A) (htrans : ∀ a : A, ∃ e : Q ≃g Q, e a = r)
    {d : ℕ} (hd : ∀ a, Q.degree a ≤ d) {T : SimpleGraph B} (hT : T.IsTree)
    {f : A → B} {L k N : ℕ} (hf : FibersBounded f k)
    (hwalk : EdgeWalkBound Q T f L) (hball : BallBound T L N) :
    ∃ R : ℕ, ∀ u v : A, (he : Q.dist r u = Q.dist r v) →
      (Q.induce {z : A | Q.dist r u ≤ Q.dist r z}).Reachable
        ⟨u,by simp⟩ ⟨v,by change Q.dist r u ≤ Q.dist r v; exact he.le⟩ → Q.dist u v ≤ R := by
  classical
  let K := k*N+1
  let M := K*d
  obtain ⟨D,hD⟩ := exists_uniform_tightCut_radius r (Set.toFinite (Q.neighborSet r)) htrans M
  let m := 2*D+1
  let n := 2*(M*m)+2*K+2
  let R₀ := 2*D+n+1
  refine ⟨2*R₀,?_⟩
  intro u v he hr
  by_contra! hfar
  have ht := hQ.dist_triangle (u := u) (v := r) (w := v)
  rw [dist_comm (u := u) (v := r),← he] at ht
  have hn : D+n+1 ≤ Q.dist r u := by unfold R₀ at hfar; omega
  obtain ⟨p,hp⟩ := hQ.exists_walk_length_eq_dist r u
  let s := Q.dist r u-(D+n+1)
  let w : Fin n → A := fun i => p.getVert (s+i.val)
  have hidx (i : Fin n) : s+i.val ≤ p.length := by have := i.isLt; unfold s; omega
  have hgeom (i : Fin n) := geodesic_dist_getVert hQ p hp (hidx i)
  have hw : Function.Injective w := by
    intro i j hh
    have hh' := congrArg (Q.dist r) hh
    change Q.dist r (p.getVert (s+i.val)) = Q.dist r (p.getVert (s+j.val)) at hh'
    rw [(hgeom i).1,(hgeom j).1] at hh'
    exact Fin.ext (by omega)
  obtain ⟨W,hW,hWfin,hWcard,hbal⟩ := regularTreeMap_weighted_separator hT w hf hwalk hball r
  have hWcard' : W.ncard ≤ K := hWcard
  have hbound := orientedCut_degree_bound hWfin hd
  have hM : (orientedCut Q W).ncard ≤ M :=
    hbound.2.trans (Nat.mul_le_mul_right d hWcard')
  have hmark : ({i : Fin n | w i ∈ W} : Set (Fin n)).ncard ≤ K :=
    (Set.ncard_le_ncard_of_injOn w (fun _ hz => hz) hw.injOn hWfin).trans hWcard'
  have hcount := Set.ncard_add_ncard_compl {i : Fin n | w i ∈ W}
  simp only [Nat.card_fin] at hcount
  have hn₁ : M*m < ({i : Fin n | w i ∉ W} : Set (Fin n)).ncard := by
    have hcount' : ({i : Fin n | w i ∈ W} : Set (Fin n)).ncard +
        ({i : Fin n | w i ∉ W} : Set (Fin n)).ncard = n := hcount
    have hn_eq : n = 2*(M*m)+2*K+2 := rfl
    omega
  have hn₂ : 2*(M*m) < Fintype.card (Fin n) := by simp [n]; omega
  obtain ⟨U,hU,hUf,hUc,hUplus,hUminus⟩ := exists_weighted_tightCut hQ hW hbound.1 hM hn₁ hn₂ hbal
  have hmpos : 0 < m := by simp [m]
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show
    ({i : Fin n | w i ∈ U} : Set (Fin n)).ncard ≠ 0 by omega)
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show
    ({i : Fin n | w i ∉ U} : Set (Fin n)).ncard ≠ 0 by omega)
  let q := (p.drop s).take (n-1)
  have hqlen : q.length = n-1 := by
    change ((p.drop s).take (n-1)).length = n-1
    rw [Walk.take_length,Walk.drop_length,min_eq_left]
    unfold s; omega
  have hqget (i : Fin n) : q.getVert i.val = w i := by
    change ((p.drop s).take (n-1)).getVert i.val = p.getVert (s+i.val)
    rw [Walk.take_getVert,min_eq_right (by have := i.isLt; omega),Walk.drop_getVert]
  have hiq : w i ∈ q.support := hqget i ▸ q.getVert_mem_support i.val
  have hjq : w j ∈ q.support := hqget j ▸ q.getVert_mem_support j.val
  -- Use an actual subwalk between the marked vertices.
  -- A crossing somewhere on q exists because its support meets both sides.
  have hcross : ∃ a b : A, a ∈ q.support ∧ (a,b) ∈ orientedCut Q U := by
    have H {x y : A} (p : Q.Walk x y) (hi' : ∃ z ∈ p.support, z ∈ U)
        (hj' : ∃ z ∈ p.support, z ∉ U) :
        ∃ a b : A, a ∈ p.support ∧ (a,b) ∈ orientedCut Q U := by
      by_cases hx : x ∈ U
      · obtain ⟨z,hz,hzu⟩ := hj'
        obtain ⟨a,b,ha,_,hab⟩ := walk_crosses_orientedCut (p.takeUntil z hz) hx hzu
        exact ⟨a,b,p.support_takeUntil_subset_support hz ha,hab⟩
      · obtain ⟨z,hz,hzu⟩ := hi'
        obtain ⟨a,b,ha,_,hab⟩ := walk_crosses_cut_of_diff (p.takeUntil z hz) (fun h => hx (h.mpr hzu))
        exact ⟨a,b,p.support_takeUntil_subset_support hz ha,hab⟩
    exact H q ⟨w i,hiq,hi⟩ ⟨w j,hjq,hj⟩
  obtain ⟨a,b,ha,hab⟩ := hcross
  obtain ⟨j',hj',hj'le⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  have hj'n : j' < n := by omega
  let j₀ : Fin n := ⟨j',hj'n⟩
  have haeq : a = w j₀ := hj'.symm.trans (hqget j₀)
  have har : Q.dist r a = s+j' := haeq ▸ (hgeom j₀).1
  have hau : Q.dist a u = p.length-(s+j') := haeq ▸ (hgeom j₀).2
  have hradius := hD U ⟨hU,hUf,hUc⟩ a b hab
  have hinterval (z : A) (hz : z ∈ cutBoundary Q U) :
      Q.dist r a-D ≤ Q.dist r z ∧ Q.dist r z ≤ Q.dist r a+D := by
    have h₁ := hQ.dist_triangle (u := r) (v := a) (w := z)
    have h₂ := hQ.dist_triangle (u := r) (v := z) (w := a)
    rw [dist_comm (u := z) (v := a)] at h₂
    have h₃ := hradius z hz
    omega
  have hbelow (z : A) (hz : z ∈ cutBoundary Q U) : Q.dist r z < Q.dist r u := by
    have h := (hinterval z hz).2
    unfold s at har
    omega
  have hnear (z : A) (hz : z ∈ cutBoundary Q U) : Q.dist u z ≤ R₀ := by
    have h := hQ.dist_triangle (u := u) (v := a) (w := z)
    rw [dist_comm (u := u) (v := a)] at h
    have := hradius z hz
    unfold s at hau
    unfold R₀
    omega
  have huvSide : u ∈ U ↔ v ∈ U := by
    by_contra h
    let j : Q.induce {z : A | Q.dist r u ≤ Q.dist r z} →g Q := ⟨Subtype.val,fun h => h⟩
    obtain ⟨a',b',ha',_,he'⟩ := walk_crosses_cut_of_diff (hr.some.map j) h
    rw [Walk.support_map] at ha'
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha'
    exact (not_lt_of_ge z.property) (hbelow _ (cutBoundary_fst_mem he'))
  have hrvSide : r ∈ U ↔ v ∈ U := by
    by_contra h
    obtain ⟨p',hp'⟩ := hQ.exists_walk_length_eq_dist r v
    obtain ⟨a',b',ha',_,he'⟩ := walk_crosses_cut_of_diff p' h
    have haz := cutBoundary_fst_mem he'
    have h₁ := dist_end_le_walk_length_of_mem_support p' ha'
    obtain ⟨i',hi',hi'le⟩ := Walk.mem_support_iff_exists_getVert.mp ha'
    have h₂ := (geodesic_dist_getVert hQ p' hp' hi'le).2
    have h₃ := (geodesic_dist_getVert hQ p' hp' hi'le).1
    rw [hi'] at h₂ h₃
    have h₄ := hQ.dist_triangle (u := r) (v := a') (w := u)
    rw [dist_comm (u := a') (v := u)] at h₄
    have h₅ := hQ.dist_triangle (u := u) (v := a') (w := v)
    have h₆ := hnear a' haz
    omega
  have hend := hrvSide.trans huvSide.symm
  let Opp : Set (Fin n) := {i | ¬ (r ∈ U ↔ w i ∈ U)}
  have hOpp : Opp.ncard ≤ m := by
    let J := Finset.Icc (Q.dist r a-D) (Q.dist r a+D)
    have hmap (i : Fin n) (hi : i ∈ Opp) : s+i.val ∈ (↑J : Set ℕ) := by
      have hh := geodesic_opposite_dist_interval hQ p hp hend (hidx i) hinterval hi
      exact Finset.mem_Icc.mpr hh
    have hinj : Function.Injective (fun i : Fin n => s+i.val) :=
      fun i j he => Fin.ext (by change s+i.val = s+j.val at he; omega)
    have hle := Set.ncard_le_ncard_of_injOn _ hmap hinj.injOn J.finite_toSet
    rw [Set.ncard_coe_finset,Nat.card_Icc] at hle
    unfold m
    omega
  by_cases hru : r ∈ U
  · have hsub : {i : Fin n | w i ∉ U} ⊆ Opp := fun _ h hh => h (hh.mp hru)
    exact (not_le_of_gt hUminus) ((Set.ncard_le_ncard hsub).trans hOpp)
  · have hsub : {i : Fin n | w i ∈ U} ⊆ Opp := fun _ h hh => hru (hh.mpr h)
    exact (not_le_of_gt hUplus) ((Set.ncard_le_ncard hsub).trans hOpp)

theorem regularTreeMap_exists_quasiIsometry_tree {A B : Type*} {Q : SimpleGraph A}
    [Q.LocallyFinite] (hQ : Q.Connected) (r : A)
    (htrans : ∀ a : A, ∃ e : Q ≃g Q, e a = r) {d : ℕ} (hd : ∀ a, Q.degree a ≤ d)
    {T : SimpleGraph B} (hT : T.IsTree) {f : A → B} {L k N : ℕ}
    (hf : FibersBounded f k) (hwalk : EdgeWalkBound Q T f L) (hball : BallBound T L N) :
    ∃ R : ℕ, (Q.sphereClusterTree r).IsTree ∧
      Q.IsNatGraphQuasiIsometry (Q.sphereClusterTree r) 1 R (Q.sphereClusterMap r) := by
  obtain ⟨R,hR⟩ := regularTreeMap_sphere_bottleneck hQ r htrans hd hT hf hwalk hball
  exact ⟨R,isTree_sphereClusterTree hQ r,hQ.isNatGraphQuasiIsometry_sphereClusterMap_of_bottleneck r R hR⟩

end ThompsonLean
