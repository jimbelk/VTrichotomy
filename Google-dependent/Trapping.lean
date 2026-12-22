import PureDynamics

/-! # Trapping cylinders, compact-uniform entrance, and convergence in a trap -/
namespace Trichotomy
open Set Filter Topology
open scoped Pointwise

/-- The infinite repetition of a nonempty finite word. -/
def repeatTail (v : Word) (hv : v ≠ []) : Cantor :=
  fun n => v[n % v.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hv))

theorem prependWord_repeatTail {v : Word} (hv : v ≠ []) :
    PiNat.prependWord v (repeatTail v hv) = repeatTail v hv := by
  ext n
  rcases lt_or_ge n v.length with hn | hn
  · rw [PiNat.prependWord_apply_of_lt hn, repeatTail]
    simp [Nat.mod_eq_of_lt hn]
  · rw [PiNat.prependWord_apply_of_le hn, repeatTail, repeatTail]
    have he : (n-v.length) % v.length = n % v.length := by
      conv_rhs => rw [← Nat.sub_add_cancel hn, Nat.add_mod_right]
    simp [he]

/-- Every strict self-prefix branch has its unique attracting fixed ray. -/
theorem Branch.exists_fixed_extension {g : V} {u v : Word}
    (h : Branch g u (u ++ v)) (hv : v ≠ []) :
    ∃ q ∈ PiNat.wordCylinder u, g • q = q ∧ 0 < displacement g q := by
  let q := PiNat.prependWord u (repeatTail v hv)
  have hq : q ∈ PiNat.wordCylinder u := PiNat.prependWord_mem_wordCylinder _ _
  refine ⟨q,hq,?_,?_⟩
  · dsimp [q]
    rw [h, PiNat.prependWord_append, prependWord_repeatTail hv]
  · rw [h.displacement_eq hq, branchChange, List.length_append, Nat.cast_add, add_sub_cancel_left]
    exact_mod_cast List.length_pos_iff.mpr hv

theorem Branch.extension_mapsTo {g : V} {u v : Word} (h : Branch g u (u ++ v)) :
    Set.MapsTo (fun x => g • x) (PiNat.wordCylinder u) (PiNat.wordCylinder u) :=
  fun _ hx => (List.prefix_append u v).wordCylinder_subset (h.smul_mem hx)

theorem mapsTo_pow {g : V} {B : Set Cantor} (h : Set.MapsTo (fun x => g • x) B B)
    (n : ℕ) : Set.MapsTo (fun x => g^n • x) B B := by
  intro x hx
  induction n with
  | zero => simpa
  | succ n ih =>
    change g^(n+1) • x ∈ B
    rw [pow_succ', mul_smul]
    exact h ih

/-- Every cylinder around a sink may be shrunk to an arbitrarily deep trapping cylinder. -/
theorem sink_trapping {g : V} {q : Cantor} (hq : q ∈ sinks g) (L : ℕ) :
    ∃ u v : Word, L ≤ u.length ∧ q ∈ PiNat.wordCylinder u ∧ v ≠ [] ∧ Branch g u (u ++ v) := by
  obtain ⟨a,b,ha,hqa⟩ := exists_branch g q
  let u := initialWord q (max a.length L)
  have hqu : q ∈ PiNat.wordCylinder u := mem_prefix _ _
  have hau : a <+: u := by
    rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hqa hqu with h | h
    · exact h
    · have he := h.eq_of_length_le (show a.length ≤ u.length by simp [u])
      rw [he]
  obtain ⟨s,hs⟩ := hau
  have H : Branch g u (b ++ s) := by rw [← hs]; exact ha.refine s
  have hqb := H.smul_mem hqu
  rw [hq.1] at hqb
  have hd := H.displacement_eq hqu
  have hlen : u.length < (b ++ s).length := by
    have := hq.2
    rw [hd, branchChange] at this
    omega
  have hpre : u <+: b ++ s := by
    rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hqu hqb with h | h
    · exact h
    · exact False.elim (by have := h.length_le; omega)
  obtain ⟨v,hv⟩ := hpre
  refine ⟨u,v,by simp [u],hqu,?_,hv ▸ H⟩
  rintro rfl
  simp at hv
  have he := congrArg List.length hv
  omega

/-- Iterates of a strict self-prefix branch approach its fixed ray in every cylinder. -/
theorem Branch.eventually_mem_cylinder {g : V} {u v : Word} {x q : Cantor}
    (h : Branch g u (u ++ v)) (hv : v ≠ []) (hx : x ∈ PiNat.wordCylinder u)
    (hq : q ∈ PiNat.wordCylinder u) (hf : g • q = q) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, g ^ n • x ∈ PiNat.cylinder q k := by
  refine ⟨k,?_⟩
  intro n hn
  let w := u ++ (List.replicate n v).flatten
  have H : Branch (g ^ n) u w := h.iterate_extension n
  have hqx : q ∈ PiNat.wordCylinder w := by
    simpa only [pow_smul_of_fixed hf n] using H.smul_mem hq
  have hxx := H.smul_mem hx
  have hp := List.length_pos_iff.mpr hv
  have hlen : (List.replicate n v).flatten.length = n * v.length := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, Nat.succ_mul, Nat.add_comm]
  have hw : k ≤ w.length := by
    simp only [w,List.length_append,hlen]
    have : n ≤ n * v.length := by
      simpa using Nat.mul_le_mul_left n (show 1 ≤ v.length by omega)
    omega
  rw [← PiNat.cylinder_eq_wordCylinder hqx] at hxx
  exact PiNat.cylinder_anti q hw hxx

/-- A useful criterion for convergence in the actual product topology. -/
theorem tendsto_of_eventually_mem_cylinder {f : ℕ → Cantor} {q : Cantor}
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, f n ∈ PiNat.cylinder q k) :
    Tendsto f atTop (𝓝 q) := by
  apply tendsto_nhds.mpr
  intro U hU hq
  obtain ⟨B,⟨y,k,rfl⟩,hy,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hq hU
  have he : PiNat.cylinder y k = PiNat.cylinder q k := by
    rw [← PiNat.wordCylinder_reverse_res, ← PiNat.wordCylinder_reverse_res]
    apply congrArg PiNat.wordCylinder
    apply congrArg List.reverse
    exact (PiNat.res_eq_res).mpr (PiNat.mem_cylinder_iff.mp ((PiNat.mem_cylinder_comm _ _ _).mp hy))
  rw [he] at hsub
  obtain ⟨N,hN⟩ := h k
  exact eventually_atTop.mpr ⟨N,fun n hn => hsub (hN n hn)⟩

theorem Branch.tendsto_fixed_extension {g : V} {u v : Word} {x q : Cantor}
    (h : Branch g u (u ++ v)) (hv : v ≠ []) (hx : x ∈ PiNat.wordCylinder u)
    (hq : q ∈ PiNat.wordCylinder u) (hf : g • q = q) :
    Tendsto (fun n : ℕ => g ^ n • x) atTop (𝓝 q) :=
  tendsto_of_eventually_mem_cylinder (h.eventually_mem_cylinder hv hx hq hf)

/-- The forward basin of a set. -/
def basin (g : V) (B : Set Cantor) : Set Cantor :=
  ⋃ n : ℕ, (fun x : Cantor => g^n • x) ⁻¹' B

theorem continuous_action (g : V) : Continuous (fun x : Cantor => g • x) :=
  (g : Cantor ≃ₜ Cantor).continuous

theorem isOpen_basin {g : V} {B : Set Cantor} (hB : IsOpen B) :
    IsOpen (basin g B) :=
  isOpen_iUnion (fun n => hB.preimage (continuous_action (g ^ n)))

theorem basin_uniform_entrance {g : V} {B Q : Set Cantor}
    (hB : IsOpen B) (hg : Set.MapsTo (fun x => g • x) B B)
    (hQ : IsCompact Q) (hsub : Q ⊆ basin g B) :
    ∃ N : ℕ, ∀ x ∈ Q, g ^ N • x ∈ B := by
  obtain ⟨t,ht⟩ := hQ.elim_finite_subcover
    (fun n : ℕ => (fun x : Cantor => g^n • x) ⁻¹' B)
    (fun n => hB.preimage (continuous_action (g^n))) hsub
  refine ⟨t.sup id,?_⟩
  intro x hx
  obtain ⟨n,hn,hxn⟩ := Set.mem_iUnion₂.mp (ht hx)
  have hle : n ≤ t.sup id := Finset.le_sup (f := id) hn
  change g^n • x ∈ B at hxn
  have h := mapsTo_pow hg (t.sup id - n) hxn
  change g^(t.sup id - n) • (g^n • x) ∈ B at h
  rw [← mul_smul, ← pow_add, Nat.sub_add_cancel hle] at h
  exact h

/-- Exact iterated contraction on an invariant branch, for all pairs. -/
theorem Branch.distance_pow {g : V} {u v : Word} (h : Branch g u (u ++ v))
    {x y : Cantor} (hx : x ∈ PiNat.wordCylinder u) (hy : y ∈ PiNat.wordCylinder u) (n : ℕ) :
    cantorDist (g^n • x) (g^n • y) = ((1/2 : ℝ)^v.length)^n * cantorDist x y := by
  have hr : ∀ z ∈ PiNat.wordCylinder u, (2 : ℝ)^(-displacement g z) = (1/2 : ℝ)^v.length := by
    intro z hz
    rw [h.displacement_eq hz, branchChange, List.length_append, Nat.cast_add, add_sub_cancel_left,
      zpow_neg, zpow_natCast, one_div, inv_pow]
  induction n with
  | zero => simp
  | succ n ih =>
    have hnx := mapsTo_pow h.extension_mapsTo n hx
    have hny := mapsTo_pow h.extension_mapsTo n hy
    rw [pow_succ' g, mul_smul, mul_smul, h.similarity hnx hny, hr _ hnx, ih, pow_succ', mul_assoc]

/-- A one-sided Lipschitz bound, rather than a bi-Lipschitz constant. -/
def LipBound (g : V) (Q : Set Cantor) (K : ℝ) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, cantorDist (g • x) (g • y) ≤ K * cantorDist x y

/-- The compact-uniform contraction estimate, expressed using any initial one-sided bound. -/
theorem Branch.uniform_contraction {g : V} {u v : Word} (h : Branch g u (u ++ v))
    {Q : Set Cantor} (hQ : IsCompact Q) (hsub : Q ⊆ basin g (PiNat.wordCylinder u)) :
    ∃ N : ℕ, (∀ x ∈ Q, g^N • x ∈ PiNat.wordCylinder u) ∧
      ∀ n ≥ N, ∀ K : ℝ, LipBound (g^N) Q K →
        LipBound (g^n) Q (((1/2 : ℝ)^v.length)^(n-N) * K) := by
  obtain ⟨N,hN⟩ := basin_uniform_entrance (PiNat.isOpen_wordCylinder u) h.extension_mapsTo hQ hsub
  refine ⟨N,hN,?_⟩
  intro n hn K hK x hx y hy
  have he : n = (n-N)+N := (Nat.sub_add_cancel hn).symm
  calc
    cantorDist (g^n • x) (g^n • y) =
        ((1/2 : ℝ)^v.length)^(n-N) * cantorDist (g^N • x) (g^N • y) := by
      conv_lhs => rw [he, pow_add, mul_smul, mul_smul]
      exact h.distance_pow (hN x hx) (hN y hy) (n-N)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK x hx y hy) (by positivity)

end Trichotomy
