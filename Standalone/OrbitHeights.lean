import Trapping

/-! # The two height cases for nonperiodic orbits -/
namespace Trichotomy
open Set Filter Topology
open scoped Pointwise

/-- Bounded-length binary words form a finite set. -/
theorem finite_words_le (L : ℕ) : {w : Word | w.length ≤ L}.Finite := by
  let f : (Σ n : Fin (L+1), Fin n → Bool) → Word := fun a => List.ofFn a.2
  apply (Set.finite_range f).subset
  intro w hw
  change w.length ≤ L at hw
  refine ⟨⟨⟨w.length,by omega⟩,w.get⟩,?_⟩
  exact List.ofFn_get w

theorem word_lengths_escape {w : ℕ → Word} (h : Function.Injective w) :
    ∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N, K < (w n).length := by
  intro K
  have hf := (finite_words_le K).preimage h.injOn
  obtain ⟨B,hB⟩ := hf.bddAbove
  refine ⟨B+1,?_⟩
  intro n hn
  by_contra! hle
  have hnB := hB (show n ∈ w ⁻¹' {w : Word | w.length ≤ K} from hle)
  omega

/-- After any prescribed index, a sequence escaping to infinity has a strict minimum
of its future tail (take the last occurrence of the minimum). -/
theorem exists_strict_tail_min {f : ℕ → ℕ}
    (h : ∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N, K < f n) (i : ℕ) :
    ∃ s ≥ i, ∀ t > s, f s < f t := by
  classical
  let P := fun m : ℕ => ∃ j ≥ i, f j = m
  have hP : ∃ m, P m := ⟨f i, i, le_rfl, rfl⟩
  let m := Nat.find hP
  obtain ⟨j,hji,hjm⟩ := Nat.find_spec hP
  obtain ⟨N,hN⟩ := h m
  have hjN : j ≤ N := by
    by_contra! hh
    have := hN j hh.le
    omega
  let Q := fun j : ℕ => i ≤ j ∧ f j = m
  let s := Nat.findGreatest Q N
  have hs : Q s := Nat.findGreatest_spec hjN ⟨hji,hjm⟩
  refine ⟨s,hs.1,?_⟩
  intro t ht
  have hmin : m ≤ f t := Nat.find_min' hP ⟨t,by have := hs.1; omega,rfl⟩
  have hne : f t ≠ m := by
    intro he
    by_cases htn : t ≤ N
    · exact (Nat.findGreatest_is_greatest ht htn) ⟨by have := hs.1; omega,he⟩
    · have := hN t (by omega)
      omega
  have he := hs.2
  omega

/-- Equal depth-L orbit prefixes at a strict increasing height return yield a contracting branch. -/
theorem SourceBound.strict_return {g : V} {L : ℕ} (h : SourceBound g L)
    {x : Cantor} {s t : ℕ} (hst : s < t)
    (he : initialWord (g^s • x) L = initialWord (g^t • x) L)
    (hmin : ∀ k, s ≤ k → k < t → height g x s ≤ height g x k)
    (hstrict : height g x s < height g x t) :
    ∃ v : Word, v ≠ [] ∧ Branch (g^(t-s)) (initialWord (g^s • x) L)
      (initialWord (g^s • x) L ++ v) := by
  obtain ⟨v,hv,hlen⟩ := h.shifted_segment x s (t-s) (fun k hk =>
    hmin (s+k) (by omega) (by omega))
  let u := initialWord (g^s • x) L
  have hqu : g^t • x ∈ PiNat.wordCylinder u := by dsimp [u]; rw [he]; exact mem_prefix _ _
  have hqv := hv.smul_mem (mem_prefix (g^s • x) L)
  rw [← mul_smul, ← pow_add, Nat.sub_add_cancel hst.le] at hqv
  rw [Nat.add_sub_of_le hst.le] at hlen
  have hl : u.length < v.length := by simp only [u,prefix_length]; omega
  have hpre : u <+: v := by
    rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hqu hqv with hh | hh
    · exact hh
    · exact False.elim (by have := hh.length_le; omega)
  obtain ⟨r,hr⟩ := hpre
  refine ⟨r,?_,hr ▸ hv⟩
  rintro rfl
  simp at hr
  have := congrArg List.length hr
  omega

/-- A nonperiodic ray with heights bounded below has a forward contracting return. -/
theorem SourceBound.forward_return_of_bounded {g : V} {L : ℕ} (h : SourceBound g L)
    {x : Cantor} (hperiod : ∀ n : ℕ, 0 < n → g^n • x ≠ x)
    (hb : ∃ b : ℤ, ∀ n : ℕ, b ≤ height g x n) :
    ∃ (s d : ℕ) (u v : Word), 0 < d ∧ v ≠ [] ∧
      g^s • x ∈ PiNat.wordCylinder u ∧ Branch (g^d) u (u ++ v) := by
  classical
  obtain ⟨i,hi⟩ := exists_height_min hb
  let y := g^i • x
  have hheight : ∀ n, 0 ≤ height g y n := by
    intro n
    have he := height_add g x i n
    have hm := hi (i+n)
    change 0 ≤ height g (g^i • x) n
    omega
  have H (n : ℕ) := h.segment (w := initialWord y L) (by simp) (mem_prefix y L)
    n (fun k _ => hheight k)
  choose w hw hlen using H
  have hinj : Function.Injective w := by
    intro s t he
    have hxy : g^s • y = g^t • y := by
      obtain ⟨ξ,hξ⟩ := mem_prefix y L
      rw [← hξ, hw s ξ, hw t ξ, he]
    dsimp [y] at hxy
    rw [← mul_smul, ← pow_add, ← mul_smul, ← pow_add, Nat.add_comm s i, Nat.add_comm t i,
      pow_add, mul_smul, pow_add, mul_smul] at hxy
    have hxy' := (MulAction.injective (g^i)) hxy
    by_contra! hne
    obtain hs | ht := lt_or_gt_of_ne hne
    · have hp : g^(t-s) • x = x := by
        apply MulAction.injective (g^s)
        change g^s • (g^(t-s) • x) = g^s • x
        rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hs.le]
        exact hxy'.symm
      exact hperiod (t-s) (by omega) hp
    · have hp : g^(s-t) • x = x := by
        apply MulAction.injective (g^t)
        change g^t • (g^(s-t) • x) = g^t • x
        rw [← mul_smul, ← pow_add, Nat.add_sub_of_le ht.le]
        exact hxy'
      exact hperiod (s-t) (by omega) hp
  let S : Set ℕ := {s | ∀ t > s, (w s).length < (w t).length}
  have hS : S.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨b,hb⟩
    obtain ⟨s,hs,hmin⟩ := exists_strict_tail_min (word_lengths_escape hinj) (b+1)
    have := hb (show s ∈ S from hmin)
    omega
  let f := fun n => initialWord (g^n • y) L
  have hm : MapsTo f S {w : Word | w.length ≤ L} := fun n _ => by simp [f]
  obtain ⟨s,hs,t,ht,hne,he⟩ := hS.exists_ne_map_eq_of_mapsTo hm (finite_words_le L)
  have hc : ∃ s t : ℕ, s ∈ S ∧ s < t ∧ f s = f t := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨s,t,hs,hlt,he⟩
    · exact ⟨t,s,ht,hlt,he.symm⟩
  obtain ⟨s,t,hs,hst,he⟩ := hc
  have hstrict : ∀ k > s, height g y s < height g y k := by
    intro k hk
    have hlt : (w s).length < (w k).length := hs k hk
    have h1 := hlen s
    have h2 := hlen k
    omega
  obtain ⟨v,hv,hbr⟩ := h.strict_return (x := y) hst he
    (fun k hk _ => by rcases eq_or_lt_of_le hk with rfl | hlt
                      · exact le_rfl
                      · exact (hstrict k hlt).le)
    (hstrict t hst)
  refine ⟨s+i,t-s,f s,v,by omega,hv,?_,hbr⟩
  rw [pow_add,mul_smul]
  exact mem_prefix _ _

/-- Backward height from a forward orbit point. -/
theorem reverse_height (g : V) (x : Cantor) {n k : ℕ} (hk : k ≤ n) :
    height g⁻¹ (g^n • x) k = height g x (n-k) - height g x n := by
  have he := height_add g x (n-k) k
  rw [Nat.sub_add_cancel hk] at he
  have hxy : g^n • x = g^k • (g^(n-k) • x) := by
    rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hk]
  unfold height
  rw [inv_pow,hxy,displacement_inv_image]
  unfold height at he
  omega

/-- A strict record minimum gives a tail-preserving reversed branch up to any earlier time. -/
theorem SourceBound.record_reverse {g : V} {L : ℕ} (h : SourceBound g⁻¹ L)
    {x : Cantor} {n : ℕ} (hr : ∀ k < n, height g x n < height g x k)
    {k : ℕ} (hk : k ≤ n) :
    ∃ v : Word, Branch (g⁻¹ ^ k) (initialWord (g^n • x) L) v ∧
      (v.length : ℤ) = (L : ℤ) + height g x (n-k) - height g x n := by
  obtain ⟨v,hv,hlen⟩ := h.segment (w := initialWord (g^n • x) L) (by simp)
    (mem_prefix _ _) k (by
      intro j hj
      rw [reverse_height g x (by omega)]
      by_cases hj0 : j = 0
      · simp [hj0]
      · have := hr (n-j) (by omega)
        omega)
  refine ⟨v,hv,?_⟩
  rw [prefix_length,reverse_height g x hk] at hlen
  omega

/-- An unbounded-below height sequence has arbitrarily low strict records. -/
theorem exists_strict_record {g : V} {x : Cantor}
    (h : ¬ ∃ b : ℤ, ∀ n : ℕ, b ≤ height g x n) (B : ℤ) :
    ∃ n : ℕ, height g x n < B ∧ ∀ k < n, height g x n < height g x k := by
  classical
  have he : ∃ n : ℕ, height g x n < B := by push Not at h; exact h B
  refine ⟨Nat.find he, Nat.find_spec he,?_⟩
  intro k hk
  have hnot := Nat.find_min he hk
  have hlt := Nat.find_spec he
  exact lt_of_lt_of_le hlt (le_of_not_gt hnot)

/-- A finite collection of initial words cannot split arbitrarily low record heights
into bounded-below families. -/
theorem unbounded_records_same_prefix {g : V} {x : Cantor} (L : ℕ)
    (h : ¬ ∃ b : ℤ, ∀ n : ℕ, b ≤ height g x n) :
    ∃ w : Word, w.length = L ∧ ∀ B : ℤ, ∃ n : ℕ, height g x n < B ∧
      (∀ k < n, height g x n < height g x k) ∧ initialWord (g^n • x) L = w := by
  classical
  let f := fun a : Fin L → Bool => List.ofFn a
  by_contra! hn
  have hbound : ∀ a : Fin L → Bool, ∃ B : ℤ, ∀ n : ℕ,
      (∀ k < n, height g x n < height g x k) →
      initialWord (g^n • x) L = f a → B ≤ height g x n := by
    intro a
    obtain ⟨B,hB⟩ := hn (f a) (by simp [f])
    exact ⟨B,fun n hr he => by by_contra! hh; exact hB n hh hr he⟩
  choose B hB using hbound
  obtain ⟨b,hb⟩ := Finite.bddBelow_range B
  obtain ⟨n,hnlt,hnr⟩ := exists_strict_record h b
  let a : Fin L → Bool := fun i => (g^n • x) i
  have he : initialWord (g^n • x) L = f a := PiNat.reverse_res _ _
  have hlow := hB a n hnr he
  have hbb := hb (Set.mem_range_self a)
  omega

end Trichotomy
