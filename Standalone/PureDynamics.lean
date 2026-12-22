import PrefixHeight

/-! # Pure elements, pure powers, and trapping dynamics -/
namespace Trichotomy
open Set
open scoped Pointwise BigOperators

/-- A pure element fixes all of its periodic points. -/
def Pure (g : V) : Prop :=
  ∀ (x : Cantor) (n : ℕ), 0 < n → g ^ n • x = x → g • x = x

def sinks (g : V) : Set Cantor := {x | g • x = x ∧ 0 < displacement g x}

def sources (g : V) : Set Cantor := {x | g • x = x ∧ displacement g x < 0}

theorem sinks_subset_activeFixed (g : V) : sinks g ⊆ activeFixed g := by
  intro x hx
  exact ⟨hx.1,fun h => (ne_of_gt hx.2) (displacement_eq_zero_of_mem_identityLocus h)⟩

theorem sources_subset_activeFixed (g : V) : sources g ⊆ activeFixed g := by
  intro x hx
  exact ⟨hx.1,fun h => (ne_of_lt hx.2) (displacement_eq_zero_of_mem_identityLocus h)⟩

theorem sinks_finite (g : V) : (sinks g).Finite :=
  (activeFixed_finite g).subset (sinks_subset_activeFixed g)

theorem sources_finite (g : V) : (sources g).Finite :=
  (activeFixed_finite g).subset (sources_subset_activeFixed g)

theorem activeFixed_eq (g : V) : activeFixed g = sinks g ∪ sources g := by
  apply Set.Subset.antisymm
  · intro x hx
    have hn : displacement g x ≠ 0 :=
      fun h => hx.2 ((mem_identityLocus_iff_fixed_and_zero g x).mpr ⟨hx.1,h⟩)
    rcases lt_or_gt_of_ne hn with hl | hg
    · exact Or.inr ⟨hx.1, hl⟩
    · exact Or.inl ⟨hx.1, hg⟩
  · exact Set.union_subset (sinks_subset_activeFixed g) (sources_subset_activeFixed g)

theorem Pure.inv {g : V} (h : Pure g) : Pure g⁻¹ := by
  intro x n hn hf
  have hh : g ^ n • x = x := by simpa only [inv_inv] using inverse_pow_fixed hf
  simpa only [pow_one] using inverse_pow_fixed (n := 1) (by simpa using h x n hn hh)

theorem sinks_inv (g : V) : sinks g⁻¹ = sources g := by
  ext x
  constructor
  · intro hx
    have hf : g • x = x := by
      have hh := inverse_pow_fixed (n := 1) (g := g⁻¹) (by simpa using hx.1)
      simpa using hh
    refine ⟨hf,?_⟩
    have hd := displacement_inv_image g x
    rw [hf] at hd
    exact (by have := hx.2; omega)
  · intro hx
    have hf : g⁻¹ • x = x := by
      simpa using inverse_pow_fixed (n := 1) (g := g) (by simpa using hx.1)
    refine ⟨hf,?_⟩
    have hd := displacement_inv_image g x
    rw [hx.1] at hd
    exact (by have := hx.2; omega)

theorem sources_inv (g : V) : sources g⁻¹ = sinks g := by
  simpa using (sinks_inv g⁻¹).symm

theorem identityLocus_inv (g : V) : identityLocus g⁻¹ = identityLocus g := by
  simp [identityLocus]

theorem Pure.pow {g : V} (h : Pure g) {n : ℕ} (hn : 0 < n) : Pure (g ^ n) := by
  intro x m hm hf
  rw [← pow_mul] at hf
  exact pow_smul_of_fixed (h x (n*m) (Nat.mul_pos hn hm) hf) n

theorem Pure.pow_fixed_iff {g : V} (h : Pure g) {x : Cantor} {n : ℕ} (hn : 0 < n) :
    g ^ n • x = x ↔ g • x = x :=
  ⟨h x n hn,fun hf => pow_smul_of_fixed hf n⟩

theorem Pure.identityLocus_pow {g : V} (h : Pure g) {n : ℕ} (hn : 0 < n) :
    identityLocus (g ^ n) = identityLocus g := by
  ext x
  rw [mem_identityLocus_iff_fixed_and_zero, mem_identityLocus_iff_fixed_and_zero]
  have hpos : (0 : ℤ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨hf,hz⟩
    have hg := h x n hn hf
    rw [displacement_pow_of_fixed hg] at hz
    exact ⟨hg,(mul_eq_zero.mp hz).resolve_left (ne_of_gt hpos)⟩
  · rintro ⟨hg,hz⟩
    exact ⟨pow_smul_of_fixed hg n,by rw [displacement_pow_of_fixed hg,hz,mul_zero]⟩

theorem Pure.sinks_pow {g : V} (h : Pure g) {n : ℕ} (hn : 0 < n) :
    sinks (g ^ n) = sinks g := by
  ext x
  have hp : (0 : ℤ) < n := by exact_mod_cast hn
  constructor
  · intro hx
    have hf := h x n hn hx.1
    refine ⟨hf,?_⟩
    have hd := hx.2
    rw [displacement_pow_of_fixed hf] at hd
    exact (mul_pos_iff_of_pos_left hp).mp hd
  · intro hx
    refine ⟨pow_smul_of_fixed hx.1 n,?_⟩
    rw [displacement_pow_of_fixed hx.1]
    exact mul_pos hp hx.2

theorem Pure.sources_pow {g : V} (h : Pure g) {n : ℕ} (hn : 0 < n) :
    sources (g ^ n) = sources g := by
  rw [← sinks_inv, ← sinks_inv, ← inv_pow]
  exact h.inv.sinks_pow hn

theorem Pure.eq_one_of_pow_eq_one {g : V} (h : Pure g) {n : ℕ} (hn : 0 < n)
    (he : g ^ n = 1) : g = 1 := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := Cantor)
  intro x
  rw [one_smul]
  exact h x n hn (by rw [he,one_smul])

/-- Existential certificate of a positive return to an extension of a word. -/
def SelfReturn (g : V) (w : Word) (n : ℕ) : Prop :=
  0 < n ∧ ∃ v : Word, Branch (g ^ n) w (w ++ v)

/-- A periodic orbit, oriented to have nonnegative total height, reaches a depth-L word
with a self-return. This replaces simulation of every finite-word run for the exponent proof. -/
theorem SourceBound.periodic_selfReturn {g : V} {L p : ℕ} (h : SourceBound g L)
    {x : Cantor} (hp : 0 < p) (hf : g ^ p • x = x) (hs : 0 ≤ height g x p) :
    ∃ i : ℕ, SelfReturn g (initialWord (g ^ i • x) L) p := by
  obtain ⟨i,hi⟩ := exists_height_min (periodic_height_bounded hp hf hs)
  let y := g ^ i • x
  let w := initialWord y L
  have hy : g ^ p • y = y := by
    dsimp [y]
    rw [← mul_smul, ← pow_add, Nat.add_comm, pow_add, mul_smul, hf]
  have hmin : ∀ k < p, height g x i ≤ height g x (i+k) := fun k _ => hi (i+k)
  obtain ⟨v,hv,hlen⟩ := h.shifted_segment x i p hmin
  change Branch (g^p) w v at hv
  have hw : y ∈ PiNat.wordCylinder w := mem_prefix _ _
  have hsv : y ∈ PiNat.wordCylinder v := by simpa only [hy] using hv.smul_mem hw
  have hL : L ≤ v.length := by have := hi (i+p); omega
  have hpre : w <+: v := by
    rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hw hsv with hh | hh
    · exact hh
    · have he := hh.eq_of_length_le (show w.length ≤ v.length by simpa [w] using hL)
      rw [he]
  obtain ⟨r, hr⟩ := hpre
  exact ⟨i,hp,r,hr ▸ hv⟩

/-- Pick one positive self-return time when one exists, otherwise use 1. -/
noncomputable def returnTime (g : V) (w : Word) : ℕ := by
  classical
  exact if h : ∃ n, SelfReturn g w n then h.choose else 1

theorem returnTime_pos (g : V) (w : Word) : 0 < returnTime g w := by
  classical
  unfold returnTime
  split
  · rename_i h
    exact h.choose_spec.1
  · decide

theorem returnTime_spec {g : V} {w : Word} (h : ∃ n, SelfReturn g w n) :
    SelfReturn g w (returnTime g w) := by
  classical
  simp only [returnTime, dite_eq_left h]
  exact h.choose_spec

/-- A multiple of a period is still a period. -/
theorem pow_fixed_of_dvd {g : V} {x : Cantor} {p n : ℕ}
    (hp : g ^ p • x = x) (hd : p ∣ n) : g ^ n • x = x := by
  obtain ⟨r,rfl⟩ := hd
  rw [pow_mul]
  exact pow_smul_of_fixed hp r

/-- A single exponent works for all periodic rays of this orientation.
No decidability assumption about return certificates is needed. -/
theorem SourceBound.uniform_positive_periods {g : V} {L : ℕ} (h : SourceBound g L) :
    ∃ N : ℕ, 0 < N ∧ ∀ (x : Cantor) (p : ℕ), 0 < p → g^p • x = x →
      0 ≤ height g x p → g^N • x = x := by
  classical
  let F : (Fin L → Bool) → ℕ := fun a => returnTime g (List.ofFn a)
  let N := ∏ a : Fin L → Bool, F a
  refine ⟨N, Finset.prod_pos (fun a _ => returnTime_pos g (List.ofFn a)), ?_⟩
  intro x p hp hf hs
  obtain ⟨i,hi⟩ := h.periodic_selfReturn hp hf hs
  let y := g ^ i • x
  let w := initialWord y L
  have hw : w.length = L := prefix_length y L
  let a : Fin L → Bool := fun j => w.get ⟨j,by omega⟩
  have he : List.ofFn a = w := by
    apply List.ext_get
    · simpa using hw.symm
    · intro k hk hk'
      simp only [List.get_eq_getElem, List.getElem_ofFn, a]
  have ht := returnTime_spec (show ∃ n, SelfReturn g w n from ⟨p,hi⟩)
  obtain ⟨hr,v,hv⟩ := ht
  have hy : g^p • y = y := by
    dsimp [y]
    rw [← mul_smul, ← pow_add, Nat.add_comm, pow_add, mul_smul, hf]
  have hyp : (g ^ returnTime g w)^p • y = y := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_smul_of_fixed hy _
  have hfix := hv.fixed_of_periodic_of_extension (mem_prefix y L) hp hyp
  have hd : returnTime g w ∣ N := by
    rw [← he]
    exact Finset.dvd_prod_of_mem F (Finset.mem_univ a)
  have hyN := pow_fixed_of_dvd hfix hd
  change g^N • (g^i • x) = g^i • x at hyN
  rw [← mul_smul, ← pow_add, Nat.add_comm, pow_add, mul_smul] at hyN
  exact (MulAction.injective (g ^ i)) hyN

/-- Every element of V has a positive pure power (first assertion of Lemma 2.1). -/
theorem exists_pure_power (g : V) : ∃ n : ℕ, 0 < n ∧ Pure (g ^ n) := by
  obtain ⟨L,_,hg,hi⟩ := exists_common_sourceBound g
  obtain ⟨N,hN,hpos⟩ := hg.uniform_positive_periods
  obtain ⟨M,hM,hneg⟩ := hi.uniform_positive_periods
  refine ⟨N*M,Nat.mul_pos hN hM,?_⟩
  intro x p hp hf
  rw [← pow_mul] at hf
  have hperiod : 0 < N*M*p := Nat.mul_pos (Nat.mul_pos hN hM) hp
  by_cases hs : 0 ≤ height g x (N*M*p)
  · exact pow_fixed_of_dvd (hpos x _ hperiod hf hs) (dvd_mul_right N M)
  · have hinv := inverse_pow_fixed hf
    have hs' : 0 ≤ height g⁻¹ x (N*M*p) := by
      rw [inverse_height_period hf]
      omega
    have hh := hneg x _ hperiod hinv hs'
    have hfix : g ^ M • x = x := by simpa only [inv_inv] using inverse_pow_fixed hh
    exact pow_fixed_of_dvd hfix (dvd_mul_left M N)

end Trichotomy
