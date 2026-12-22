import M10Ray
namespace Trichotomy.Algorithm

def rayBound (a b : RayCode) :=
  max a.1 b.1 + (a.2.1 + 1) * (b.2.1 + 1)

def sameRay (a b : RayCode) : Bool :=
  (List.range (rayBound a b)).all fun i => ray a i == ray b i

theorem period_multiple (a : RayCode) {n : ℕ} (h : a.1 ≤ n) (k : ℕ) :
    ray a (n+(a.2.1+1)*k) = ray a n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,ray_period a _ (by omega),ih]

theorem sameRay_iff (a b : RayCode) : sameRay a b = true ↔ ray a = ray b := by
  rw [sameRay,List.all_eq_true]
  constructor
  · intro h
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hl : n < rayBound a b
      · exact beq_iff_eq.mp (h n (List.mem_range.mpr hl))
      unfold rayBound at hl
      let p := (a.2.1+1)*(b.2.1+1)
      have hp : 0 < p := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      let m := n-p
      have ha : a.1 ≤ m := by dsimp [m,p]; omega
      have hb : b.1 ≤ m := by dsimp [m,p]; omega
      have he : n = m+p := by dsimp [m,p]; omega
      have hm := ih m (by omega)
      rw [he]
      unfold p
      rw [period_multiple a ha,Nat.mul_comm,period_multiple b hb,hm]
  · intro h i _
    simp [h]

end Trichotomy.Algorithm
