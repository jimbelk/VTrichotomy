import FiniteDisplacement
import Mathlib.Geometry.Group.WordMetric
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Group.Pointwise.Set.Card

namespace Trichotomy
open Set
open scoped Pointwise

section Length
variable {H X ι : Type*} [Group H] [MulAction H X]

def orbitBall (P : Group.Generators H ι) (x : X) (n : ℕ) : Set X :=
  {y | ∃ g : H, P.wordLength g ≤ n ∧ g • x = y}

theorem orbitBall_mono (P : Group.Generators H ι) (x : X) {n m : ℕ} (h : n ≤ m) :
    orbitBall P x n ⊆ orbitBall P x m := by
  rintro y ⟨g,hg,rfl⟩
  exact ⟨g,hg.trans h,rfl⟩

theorem orbitBall_self (P : Group.Generators H ι) (x : X) (n : ℕ) :
    x ∈ orbitBall P x n := ⟨1,by simp,rfl.trans (one_smul _ _)⟩

/-- An orbit ball that does not grow at the next radius is the whole orbit. -/
theorem orbitBall_eq_orbit_of_stable (P : Group.Generators H ι) (x : X) (n : ℕ)
    (h : orbitBall P x (n+1) ⊆ orbitBall P x n) :
    MulAction.orbit H x ⊆ orbitBall P x n := by
  rintro y ⟨g,rfl⟩
  obtain ⟨l,rfl⟩ := P.wordProd_surjective g
  induction l with
  | nil => simpa [P.wordProd_nil] using orbitBall_self P x n
  | cons a l ih =>
    obtain ⟨k,hk,hkx⟩ := ih
    rcases a with ⟨i,b⟩
    change k • x = P.wordProd l • x at hkx
    change P.wordProd ((i,b)::l) • x ∈ orbitBall P x n
    rw [P.wordProd_cons,mul_smul,← hkx,← mul_smul]
    apply h
    refine ⟨cond b (P.val i) (P.val i)⁻¹*k, ?_,rfl⟩
    have hgen : P.wordLength (cond b (P.val i) (P.val i)⁻¹) ≤ 1 := by
      have hh := P.wordLength_wordProd_le [(i,b)]
      simpa [P.wordProd_cons,P.wordProd_nil] using hh
    exact (P.wordLength_mul_le _ _).trans (by omega)

/-- Singleton quantitative displacement, with radius exactly the size bound
on the forbidden set. No enumeration of geodesics is necessary. -/
theorem singleton_displacement_length (P : Group.Generators H ι) (x : X)
    (hinf : (MulAction.orbit H x).Infinite) (F : Finset X) (m : ℕ) (hF : F.card ≤ m) :
    ∃ g : H, P.wordLength g ≤ m ∧ g • x ∉ F := by
  classical
  by_contra! h
  have hsub : orbitBall P x m ⊆ (F : Set X) := by
    rintro y ⟨g,hg,rfl⟩
    exact h g hg
  have hfin (n : ℕ) (hn : n ≤ m) : (orbitBall P x n).Finite :=
    F.finite_toSet.subset ((orbitBall_mono P x hn).trans hsub)
  have hc : ∀ n ≤ m, n+1 ≤ (orbitBall P x n).ncard := by
    intro n hn
    induction n with
    | zero =>
      have hp := (Set.ncard_pos (hfin 0 hn)).mpr ⟨x,orbitBall_self P x 0⟩
      omega
    | succ n ih =>
      have hs : orbitBall P x n ⊂ orbitBall P x (n+1) := by
        refine ⟨orbitBall_mono P x (by omega),?_⟩
        intro hh
        exact hinf ((hfin n (by omega)).subset (orbitBall_eq_orbit_of_stable P x n hh))
      have hp := Set.ncard_lt_ncard hs (hfin (n+1) hn)
      have := ih (by omega)
      omega
  have hcard := Set.ncard_le_ncard hsub F.finite_toSet
  rw [Set.ncard_coe_finset] at hcard
  have := hc m le_rfl
  omega

end Length

/-- The manuscript's recurrence, with a harmless empty-set extension. -/
def avoidanceBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p+1, m => avoidanceBound p (p*(m+1)^2) + m

@[simp] theorem avoidanceBound_zero (m : ℕ) : avoidanceBound 0 m = 0 := rfl
@[simp] theorem avoidanceBound_succ (p m : ℕ) :
    avoidanceBound (p+1) m = avoidanceBound p (p*(m+1)^2)+m := rfl

theorem avoidanceBound_mono (p : ℕ) : Monotone (avoidanceBound p) := by
  induction p with
  | zero => intro a b hab; simp
  | succ p ih =>
    intro a b hab
    simp only [avoidanceBound_succ]
    exact Nat.add_le_add (ih (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))) hab

section FiniteFamilies
variable {H X ι : Type*} [Group H] [MulAction H X]

/-- At most |F| pairwise disjoint sets can all meet F. -/
theorem exists_disjoint_of_pairwise_family {I : Type*} [Finite I]
    (A : I → Set X) (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (F : Finset X) (hc : F.card < Nat.card I) : ∃ i, Disjoint (A i) (F : Set X) := by
  classical
  by_contra! h
  choose x hx using fun i => not_disjoint_iff.mp (h i)
  let f : I → F := fun i => ⟨x i,(hx i).2⟩
  have hf : Function.Injective f := by
    intro i j he
    by_contra hne
    have he' : x i = x j := congrArg Subtype.val he
    exact Set.disjoint_left.mp (hd hne) (hx i).1 (he'.symm ▸ (hx j).1)
  have hh := Nat.card_le_card_of_injective f hf
  exact (not_le_of_gt hc) (by simpa using hh)

/-- Disjoint copies with a uniform length bound, assuming a quantitative
avoidance bound for the fixed set E. -/
theorem bounded_disjoint_copies (len : H → ℕ) (E : Finset X) (B : ℕ → ℕ)
    (hmono : Monotone B)
    (h : ∀ F : Finset X, ∃ g : H, len g ≤ B F.card ∧
      Disjoint (g • (E : Set X)) (F : Set X)) (k : ℕ) :
    ∃ t : Fin k → H, (∀ i, len (t i) ≤ B (E.card*k)) ∧
      Pairwise fun i j => Disjoint (t i • (E : Set X)) (t j • (E : Set X)) := by
  classical
  induction k with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨t,ht,hd⟩ := ih
    let F : Finset X := Finset.univ.biUnion fun i : Fin k => E.image ((t i) • ·)
    have hF : F.card ≤ E.card*k := by
      calc
        F.card ≤ ∑ i : Fin k, (E.image ((t i) • ·)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k, E.card := Finset.sum_le_sum fun i _ => Finset.card_image_le
        _ = E.card*k := by simp [Nat.mul_comm]
    obtain ⟨g,hg,hgd⟩ := h F
    have hgd' (i : Fin k) : Disjoint (g • (E : Set X)) (t i • (E : Set X)) := by
      apply hgd.mono_right
      rintro x ⟨y,hy,rfl⟩
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨y,hy,rfl⟩⟩
    refine ⟨Fin.snoc t g,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact hg.trans (hmono (hF.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))))
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact (ht i).trans (hmono (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    · intro i j hij
      cases i using Fin.lastCases <;> cases j using Fin.lastCases
      · exact False.elim (hij rfl)
      · simpa only [Fin.snoc_last,Fin.snoc_castSucc] using hgd' _
      · simpa only [Fin.snoc_last,Fin.snoc_castSucc] using (hgd' _).symm
      · simpa only [Fin.snoc_castSucc] using hd (fun h => hij (congrArg Fin.castSucc h))

/-- The quantitative finite-set displacement lemma, for a generating family.
The single pigeonhole argument labels an image of the deleted point by
its forbidden value, or None if it already avoids F. -/
theorem finiteSet_displacement_length (P : Group.Generators H ι) (E F : Finset X)
    (hinf : ∀ x ∈ E, (MulAction.orbit H x).Infinite) (m : ℕ) (hm : F.card ≤ m) :
    ∃ g : H, P.wordLength g ≤ avoidanceBound E.card m ∧
      Disjoint (g • (E : Set X)) (F : Set X) := by
  classical
  induction E using Finset.induction_on generalizing F m with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert e E he ih =>
    let p := E.card
    let N := (m+1)^2
    have hInfE : ∀ x ∈ E, (MulAction.orbit H x).Infinite :=
      fun x hx => hinf x (Finset.mem_insert_of_mem hx)
    have hInfe := hinf e (Finset.mem_insert_self _ _)
    obtain ⟨t,ht,hd⟩ := bounded_disjoint_copies P.wordLength E (avoidanceBound p)
      (avoidanceBound_mono p) (fun F' => ih F' hInfE F'.card le_rfl) N
    let label : Fin N → Option X := fun i =>
      if t i • e ∈ F then some (t i • e) else none
    let labels : Finset (Option X) := insert none (F.image some)
    have hlabels : labels.card = F.card+1 := by
      simp [labels,Finset.card_image_of_injective _ (Option.some_injective X)]
    have hmlabel (i : Fin N) : label i ∈ labels := by
      by_cases hi : t i • e ∈ F
      · simp [label,labels,hi]
      · simp [label,labels,hi]
    have hfib : labels.card * (m+1) ≤ (Finset.univ : Finset (Fin N)).card := by
      rw [hlabels,Finset.card_univ,Fintype.card_fin]
      change (F.card+1)*(m+1) ≤ (m+1)^2
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨b,hb,hcard⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (fun i _ => hmlabel i) (show labels.Nonempty from ⟨none,by simp [labels]⟩) hfib
    let J := (Finset.univ : Finset (Fin N)).filter fun i => label i = b
    have hJ : m+1 ≤ J.card := hcard
    have ht' : ∃ h : H, P.wordLength h ≤ m ∧ ∀ i ∈ J, (h*t i) • e ∉ F := by
      cases b with
      | none =>
        refine ⟨1,by simp,?_⟩
        intro i hi
        have hval := (Finset.mem_filter.mp hi).2
        by_contra hn
        simp only [one_mul] at hn
        simp [label,hn] at hval
      | some b =>
        have hb' : b ∈ F := by simpa [labels] using hb
        have hbj : ∀ i ∈ J, t i • e = b := by
          intro i hi
          have hval := (Finset.mem_filter.mp hi).2
          by_cases h : t i • e ∈ F
          · simpa [label,h] using hval
          · simp [label,h] at hval
        have hbInf : (MulAction.orbit H b).Infinite := by
          obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
          rw [← hbj i hi,MulAction.orbit_smul]
          exact hInfe
        obtain ⟨h,hh,hmove⟩ := singleton_displacement_length P b hbInf F m hm
        exact ⟨h,hh,fun i hi => by rw [mul_smul,hbj i hi]; exact hmove⟩
    obtain ⟨h,hh,hmove⟩ := ht'
    let A : J → Set X := fun i => (h*t i.val) • (E : Set X)
    have hA : Pairwise fun i j : J => Disjoint (A i) (A j) := by
      intro i j hij
      have hh' := hd (fun he => hij (Subtype.ext he))
      apply Set.disjoint_left.mpr
      intro x hx hy
      change x ∈ (h*t i.val) • (E : Set X) at hx
      change x ∈ (h*t j.val) • (E : Set X) at hy
      rw [mul_smul] at hx hy
      rw [mem_smul_set_iff_inv_smul_mem] at hx hy
      exact Set.disjoint_left.mp hh' hx hy
    have hFJ : F.card < Nat.card J := by
      have : Nat.card J = J.card := by simp
      omega
    obtain ⟨i,hi⟩ := exists_disjoint_of_pairwise_family A hA F hFJ
    refine ⟨h*t i.val,?_,?_⟩
    · rw [Finset.card_insert_of_notMem he,avoidanceBound_succ]
      have hlen := P.wordLength_mul_le h (t i.val)
      have hti := ht i.val
      change P.wordLength (t i.val) ≤ avoidanceBound E.card (E.card*((m+1)^2)) at hti
      omega
    · apply Set.disjoint_left.mpr
      rintro x ⟨y,hy,rfl⟩ hyF
      simp only [Finset.coe_insert,mem_insert_iff] at hy
      rcases hy with rfl | hy
      · exact hmove i.val i.property hyF
      · exact Set.disjoint_left.mp hi ⟨y,hy,rfl⟩ hyF

end FiniteFamilies
end Trichotomy
