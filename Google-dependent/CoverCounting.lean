import QuantitativeDisplacement
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Trichotomy
open Set Filter
open scoped BigOperators Topology

/-- A natural recurrence is exactly the evaluation of a real polynomial. -/
noncomputable def avoidancePolynomial : ℕ → Polynomial ℝ
  | 0 => 0
  | p+1 => (avoidancePolynomial p).comp (Polynomial.C (p : ℝ) * (Polynomial.X+1)^2) + Polynomial.X

theorem avoidancePolynomial_eval (p m : ℕ) :
    (avoidancePolynomial p).eval (m : ℝ) = (avoidanceBound p m : ℝ) := by
  induction p generalizing m with
  | zero => simp [avoidancePolynomial]
  | succ p ih =>
    simp only [avoidancePolynomial, Polynomial.eval_add,Polynomial.eval_comp,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_one,avoidanceBound_succ,Nat.cast_add]
    norm_cast
    rw [ih,Nat.cast_add]

/-- The counting estimate used in Lemma 4.2 (using p*k rather than p*(k-1),
a harmless larger polynomial). -/
def coverAtomBound (p s C C₀ k : ℕ) : ℕ :=
  1+k*s*(2*C*avoidanceBound p (p*k)+C₀)

noncomputable def atomPolynomial (p s C C₀ : ℕ) : Polynomial ℝ :=
  1+Polynomial.X*Polynomial.C (s : ℝ)*
    (2*Polynomial.C (C : ℝ)*(avoidancePolynomial p).comp (Polynomial.C (p : ℝ)*Polynomial.X)+Polynomial.C (C₀ : ℝ))

theorem atomPolynomial_eval (p s C C₀ k : ℕ) :
    (atomPolynomial p s C C₀).eval (k : ℝ) = (coverAtomBound p s C C₀ k : ℝ) := by
  simp [atomPolynomial,coverAtomBound,Polynomial.eval_comp, ← Nat.cast_mul,avoidancePolynomial_eval]
  norm_num

theorem polynomial_mul_geometric_tendsto_zero (p : Polynomial ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) :
    Tendsto (fun n : ℕ => p.eval (n : ℝ) * r^n) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [add_mul] using hp.add hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial,mul_assoc] using
      (tendsto_pow_const_mul_const_pow_of_lt_one n hr hr').const_mul a

theorem exists_cover_counting_threshold (p s C C₀ : ℕ) (hs : 0 < s) :
    ∃ k : ℕ, 0 < k ∧ coverAtomBound p s C C₀ k * (s-1)^k < s^k := by
  let r : ℝ := ((s-1 : ℕ) : ℝ)/(s : ℝ)
  have hr : 0 ≤ r := by positivity
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hr' : r < 1 := by
    apply (div_lt_iff₀ hs').mpr
    rw [one_mul]
    exact_mod_cast (show s-1 < s by omega)
  have hlim := polynomial_mul_geometric_tendsto_zero (atomPolynomial p s C C₀) hr hr'
  have he := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let k := N+1
  have hlt := hN k (by omega)
  change (atomPolynomial p s C C₀).eval (k : ℝ)*r^k < 1 at hlt
  rw [atomPolynomial_eval,show r = ((s-1 : ℕ) : ℝ)/(s : ℝ) from rfl,div_pow,← mul_div_assoc] at hlt
  have hlt' := (div_lt_iff₀ (pow_pos hs' k)).mp hlt
  rw [one_mul] at hlt'
  exact ⟨k,by omega,by exact_mod_cast hlt'⟩

/-- For a distinguished good choice in each row, at most (s−1)^k
choice functions can miss all the distinguished choices. -/
theorem card_avoiding_choice {k s : ℕ} (a : Fin k → Fin s) :
    Nat.card {f : Fin k → Fin s // ∀ i, f i ≠ a i} = (s-1)^k := by
  classical
  let e : {f : Fin k → Fin s // ∀ i, f i ≠ a i} ≃ (∀ i : Fin k, {j : Fin s // j ≠ a i}) :=
    ⟨fun f i => ⟨f.val i,f.property i⟩,fun f => ⟨fun i => (f i).val,fun i => (f i).property⟩,
      by intro f; rfl,by intro f; rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_pi]
  have hc (i : Fin k) : Fintype.card {j : Fin s // j ≠ a i} = s-1 := by
    rw [Fintype.card_subtype_compl (fun j => j = a i),Fintype.card_subtype_eq,Fintype.card_fin]
  simp [hc]

/-- If every atom is covered by at least one choice in each row, then the
union bound yields one selection covering all atoms. Empty atoms can simply
be omitted from the finite index type Q. -/
theorem select_cover {k s : ℕ} {Q : Type*} [Fintype Q]
    (good : Q → Fin k → Fin s → Prop)
    (hgood : ∀ q i, ∃ j, good q i j)
    (hcount : Fintype.card Q * (s-1)^k < s^k) :
    ∃ f : Fin k → Fin s, ∀ q, ∃ i, good q i (f i) := by
  classical
  choose a ha using hgood
  let bad (q : Q) : Finset (Fin k → Fin s) :=
    Finset.univ.filter fun f => ∀ i, ¬ good q i (f i)
  have hbad (q : Q) : (bad q).card ≤ (s-1)^k := by
    let e : bad q → {f : Fin k → Fin s // ∀ i, f i ≠ a q i} := fun f =>
      ⟨f.val,fun i he => (Finset.mem_filter.mp f.property).2 i (he.symm ▸ ha q i)⟩
    have hc := Nat.card_le_card_of_injective e (fun x y h => Subtype.ext (congrArg (fun z : {f : Fin k → Fin s // ∀ i, f i ≠ a q i} => z.val) h))
    rw [card_avoiding_choice] at hc
    simpa using hc
  let B := Finset.univ.biUnion bad
  have hB : B.card < s^k := calc
    B.card ≤ ∑ q : Q,(bad q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q : Q,(s-1)^k := Finset.sum_le_sum fun q _ => hbad q
    _ = Fintype.card Q*(s-1)^k := by simp
    _ < s^k := hcount
  have hU : (Finset.univ : Finset (Fin k → Fin s)).card = s^k := by
    simp [Fintype.card_pi]
  have hNE : ∃ f : Fin k → Fin s, f ∉ B := by
    by_contra! h
    have hsub : (Finset.univ : Finset (Fin k → Fin s)) ⊆ B := fun f _ => h f
    have hc := Finset.card_le_card hsub
    omega
  obtain ⟨f,hf⟩ := hNE
  refine ⟨f,fun q => ?_⟩
  by_contra! hn
  exact hf (Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩)

end Trichotomy
