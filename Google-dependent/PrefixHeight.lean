import PrefixDynamics
import Mathlib.Order.Int.LeastGreatest

/-! # Prefix-height calculus for pure powers of Thompson group V -/

namespace Trichotomy
open Set
open scoped Pointwise

/-- Height in the forward orbit. -/
noncomputable def height (g : V) (x : Cantor) (n : ℕ) : ℤ := displacement (g ^ n) x

theorem height_add (g : V) (x : Cantor) (i n : ℕ) :
    height g x (i + n) = height g (g ^ i • x) n + height g x i := by
  unfold height
  rw [Nat.add_comm i n, pow_add, displacement_mul]

@[simp] theorem height_zero (g : V) (x : Cantor) : height g x 0 = 0 := by
  simp [height]

/-- The manuscript's tail-preservation observation, for an arbitrary starting word.
Only the intermediate heights (before the final substitution) need be nonnegative. -/
theorem SourceBound.segment {g : V} {L : ℕ} (h : SourceBound g L)
    {x : Cantor} {w : Word} (hw : L ≤ w.length) (hx : x ∈ PiNat.wordCylinder w)
    (n : ℕ) (hn : ∀ k < n, 0 ≤ height g x k) :
    ∃ v : Word, Branch (g ^ n) w v ∧
      (v.length : ℤ) = (w.length : ℤ) + height g x n := by
  induction n with
  | zero =>
    exact ⟨w, by simpa using branch_one w, by simp⟩
  | succ n ih =>
    obtain ⟨v,hv,hlen⟩ := ih (fun k hk => hn k (by omega))
    have hvlen : L ≤ v.length := by have := hn n (by omega); omega
    obtain ⟨u,hu⟩ := h.branch_on_word hvlen
    have H : Branch (g ^ (n + 1)) w u := by
      rw [pow_succ']
      exact hu.comp hv
    refine ⟨u, H, ?_⟩
    have hc := H.displacement_eq hx
    dsimp [height, branchChange] at hc ⊢
    omega

/-- The shifted version of the observation on an orbit segment. -/
theorem SourceBound.shifted_segment {g : V} {L : ℕ} (h : SourceBound g L)
    (x : Cantor) (i n : ℕ) (hn : ∀ k < n, height g x i ≤ height g x (i+k)) :
    ∃ v : Word, Branch (g ^ n) (initialWord (g ^ i • x) L) v ∧
      (v.length : ℤ) = (L : ℤ) + height g x (i+n) - height g x i := by
  have hh : ∀ k < n, 0 ≤ height g (g ^ i • x) k := by
    intro k hk
    have he := height_add g x i k
    have hi := hn k hk
    omega
  obtain ⟨v,hv,hlen⟩ := h.segment (by simp : L ≤ (initialWord (g ^ i • x) L).length)
    (mem_prefix _ _) n hh
  refine ⟨v,hv,?_⟩
  rw [prefix_length] at hlen
  have he := height_add g x i n
  omega

/-- A periodic point's heights translate by the displacement over one period. -/
theorem height_add_period {g : V} {x : Cantor} {p : ℕ} (hp : g ^ p • x = x) (n : ℕ) :
    height g x (p+n) = height g x n + height g x p := by
  rw [height_add, hp]

theorem pow_smul_of_fixed {g : V} {x : Cantor} (h : g • x = x) (n : ℕ) : g ^ n • x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, h, ih]

theorem inverse_pow_fixed {g : V} {x : Cantor} {n : ℕ} (h : g ^ n • x = x) :
    g⁻¹ ^ n • x = x := by
  rw [inv_pow]
  calc
    (g ^ n)⁻¹ • x = (g ^ n)⁻¹ • (g ^ n • x) := congrArg _ h.symm
    _ = x := inv_smul_smul _ _

theorem inverse_height_period {g : V} {x : Cantor} {p : ℕ} (hp : g ^ p • x = x) :
    height g⁻¹ x p = -height g x p := by
  unfold height
  rw [inv_pow]
  simpa only [hp] using displacement_inv_image (g ^ p) x

/-- Nonnegative total displacement of a periodic orbit implies that its heights are bounded below. -/
theorem periodic_height_bounded {g : V} {x : Cantor} {p : ℕ} (hp : 0 < p)
    (hf : g ^ p • x = x) (hs : 0 ≤ height g x p) :
    ∃ b : ℤ, ∀ n : ℕ, b ≤ height g x n := by
  let S := (Finset.range p).image (height g x)
  have hS : S.Nonempty := ⟨height g x 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩⟩
  refine ⟨S.min' hS, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < p
    · exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)
    · have hlt : n - p < n := by omega
      have hh := ih (n-p) hlt
      have he := height_add_period hf (n-p)
      rw [show p + (n-p) = n by omega] at he
      omega

/-- Rotate a bounded-below height trajectory to a genuine minimum. -/
theorem exists_height_min {g : V} {x : Cantor} (h : ∃ b : ℤ, ∀ n : ℕ, b ≤ height g x n) :
    ∃ i : ℕ, ∀ n : ℕ, height g x i ≤ height g x n := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨m,⟨i,hi⟩,hm⟩ := Int.exists_least_of_bdd (P := fun z => ∃ n, height g x n = z)
    ⟨b,by rintro _ ⟨n,rfl⟩; exact hb n⟩ ⟨height g x 0,0,rfl⟩
  exact ⟨i,fun n => hi ▸ hm (height g x n) ⟨n,rfl⟩⟩

/-- A nonempty proper extension of words strictly increases length. -/
theorem length_lt_append_of_ne_nil (u : Word) {v : Word} (hv : v ≠ []) :
    u.length < (u ++ v).length := by
  have := List.length_pos_iff.mpr hv
  simp only [List.length_append]
  omega

/-- Iterating a self-prefix branch repeats the extension without changing the source. -/
theorem Branch.iterate_extension {g : V} {u v : Word} (h : Branch g u (u ++ v)) (n : ℕ) :
    Branch (g ^ n) u (u ++ (List.replicate n v).flatten) := by
  induction n with
  | zero => simpa using branch_one u
  | succ n ih =>
    rw [pow_succ', List.replicate_succ, List.flatten_cons, ← List.append_assoc]
    exact (h.refine (List.replicate n v).flatten).comp ih

/-- Every periodic ray in a self-prefix branch is fixed by that branch map.
For a strict extension this follows by uniqueness of the periodic ray on its power branch. -/
theorem Branch.fixed_of_periodic_of_extension {g : V} {u v : Word} {x : Cantor}
    (h : Branch g u (u ++ v)) (hx : x ∈ PiNat.wordCylinder u)
    {n : ℕ} (hn : 0 < n) (hf : g ^ n • x = x) : g • x = x := by
  by_cases hv : v = []
  · subst v
    rw [List.append_nil] at h
    exact smul_eq_of_mem_identityLocus (h.mem_identityLocus hx)
  · have hy : g • x ∈ PiNat.wordCylinder u :=
      (List.prefix_append u v).wordCylinder_subset (h.smul_mem hx)
    have hfy : g ^ n • (g • x) = g • x := by
      rw [← mul_smul, ← pow_succ, pow_succ', mul_smul, hf]
    have hne : u ≠ u ++ (List.replicate n v).flatten := by
      have hlen : 0 < ((List.replicate n v).flatten).length := by
        cases n with
        | zero => omega
        | succ n =>
          simp only [List.replicate_succ, List.flatten_cons, List.length_append]
          have := List.length_pos_iff.mpr hv
          omega
      intro he
      have := congrArg List.length he
      simp only [List.length_append] at this
      omega
    exact (h.iterate_extension n).fixed_unique hne hy hx hfy hf

end Trichotomy
