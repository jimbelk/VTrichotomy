import M10Periodic

namespace Trichotomy
open Set
open scoped Pointwise

def DetWitness (a b : V) (x y : Cantor) : Prop :=
  Commute a b ∧ EventuallyPeriodic x ∧ EventuallyPeriodic y ∧
  a • x = x ∧ b • x = x ∧ a • y = y ∧ b • y = y ∧
  displacement a x * displacement b y - displacement b x * displacement a y ≠ 0

theorem DetWitness.embeds {G : Subgroup V} {a b : G} {x y : Cantor}
    (h : DetWitness a b x y) : EmbedsIn Z2 G := by
  obtain ⟨hc,_,_,ha,hb,ha',hb',hd⟩ := h
  apply embedsZ2_of_commuting_relation (a := a) (b := b) (Subtype.ext hc.eq)
  intro m n hr
  have he : (a : V)^m * (b : V)^n = 1 := congrArg Subtype.val hr
  have hx := congrArg (fun g : V => displacement g x) he
  have hy := congrArg (fun g : V => displacement g y) he
  simp only [displacement_mul, zpow_smul_of_fixed hb, displacement_zpow_of_fixed ha,
    displacement_zpow_of_fixed hb,displacement_one] at hx
  simp only [displacement_mul, zpow_smul_of_fixed hb', displacement_zpow_of_fixed ha',
    displacement_zpow_of_fixed hb',displacement_one] at hy
  constructor
  · apply (mul_eq_zero.mp (show m * (displacement a x * displacement b y -
        displacement b x * displacement a y) = 0 by
        linear_combination displacement (b : V) y * hx - displacement (b : V) x * hy)).resolve_right hd
  · apply (mul_eq_zero.mp (show n * (displacement a x * displacement b y -
        displacement b x * displacement a y) = 0 by
        linear_combination displacement (a : V) x * hy - displacement (a : V) y * hx)).resolve_right hd

theorem Pure.fixes_commuting_sink {a b : V} (hp : Pure b) (hc : Commute a b)
    {x : Cantor} (hx : x ∈ sinks a) : b • x = x := by
  let _ : Finite (sinks a) := (sinks_finite a).to_subtype
  have hs (n : ℕ) : b^n • x ∈ sinks a := by
    have hh : b^n • x ∈ b^n • sinks a := ⟨x,hx,rfl⟩
    rw [← sinks_conj, ← (hc.pow_right n).eq, mul_inv_cancel_right] at hh
    exact hh
  let f : ℕ → sinks a := fun n => ⟨_,hs n⟩
  have hn := not_injective_infinite_finite f
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨m,n,he,hne⟩ := hn
  have he' : b^m • x = b^n • x := congrArg Subtype.val he
  have hper (s t : ℕ) (hst : s < t) (hst' : b^s • x = b^t • x) : b • x = x := by
    apply hp x (t-s) (by omega)
    apply MulAction.injective (b^s)
    change b^s • (b^(t-s) • x) = b^s • x
    rw [← mul_smul,← pow_add,Nat.add_sub_of_le hst.le]
    exact hst'.symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hper m n hlt he'
  · exact hper n m hgt he'.symm

/-- Cancel the displacement at x in the second column, then take a pure
power. Its own sink supplies the second row. -/
theorem exists_triangular_witness {G : Subgroup V} (hz : EmbedsIn Z2 G) :
    ∃ a b : G, ∃ x y : Cantor, DetWitness a b x y ∧
      x ∈ sinks (a : V) ∧ x ∈ identityLocus (b : V) ∧ y ∈ sinks (b : V) := by
  obtain ⟨f,hf⟩ := hz
  let u : Z2 := Multiplicative.ofAdd (1,0)
  let v : Z2 := Multiplicative.ofAdd (0,1)
  obtain ⟨m,hm,hpm⟩ := exists_pure_power (f u : V)
  obtain ⟨n,hn,hpn⟩ := exists_pure_power (f v : V)
  let a := f u ^ m
  let c := f v ^ n
  have hac : Commute (a : V) (c : V) :=
    (((Commute.all u v).map f).pow_pow m n).map G.subtype
  have hne : (a : V) ≠ 1 := by
    intro he
    have hh : f (u^m) = f 1 := by rw [map_pow,map_one]; exact Subtype.ext he
    have eq := congrArg (fun z : Z2 => z.toAdd.1) (hf hh)
    simp [u] at eq
    omega
  obtain ⟨⟨x,hx⟩,_⟩ := hpm.both_signs_of_ne_one hne
  change x ∈ sinks (a : V) at hx
  have hcx := hpn.fixes_commuting_sink hac hx
  change (c : V) • x = x at hcx
  let i := displacement (a : V) x
  let j := displacement (c : V) x
  let d : G := c^i * a^(-j)
  have hi : i ≠ 0 := ne_of_gt hx.2
  have hdf : (d : V) • x = x := by
    change ((c : V)^i * (a : V)^(-j)) • x = x
    rw [mul_smul,zpow_smul_of_fixed hx.1,zpow_smul_of_fixed hcx]
  have hdz : displacement (d : V) x = 0 := by
    change displacement ((c : V)^i * (a : V)^(-j)) x = 0
    rw [displacement_mul,zpow_smul_of_fixed hx.1,displacement_zpow_of_fixed hcx,
      displacement_zpow_of_fixed hx.1]
    change i*j + -j*i = 0
    ring
  obtain ⟨k,hk,hpk⟩ := exists_pure_power (d : V)
  let b := d^k
  have hbn : (b : V) ≠ 1 := by
    intro he
    have hh : f (((v^n)^i * (u^m)^(-j))^k) = f 1 := by
      simp only [map_pow,map_mul,map_zpow,map_one]
      exact Subtype.ext he
    have eq := congrArg (fun z : Z2 => z.toAdd.2) (hf hh)
    simp [u,v] at eq
    grind
  obtain ⟨⟨y,hy⟩,_⟩ := hpk.both_signs_of_ne_one hbn
  change y ∈ sinks (b : V) at hy
  have hab : Commute (a : V) (b : V) :=
    ((hac.zpow_right i).mul_right ((Commute.refl (a : V)).zpow_right (-j))).pow_right k
  have hbx : (b : V) • x = x := pow_smul_of_fixed hdf k
  have hbz : displacement (b : V) x = 0 := by
    change displacement ((d : V)^k) x = 0
    rw [displacement_pow_of_fixed hdf,hdz,mul_zero]
  refine ⟨a,b,x,y,⟨hab,activeFixed_eventuallyPeriodic (sinks_subset_activeFixed _ hx),
    activeFixed_eventuallyPeriodic (sinks_subset_activeFixed _ hy),hx.1,hbx,
    hpm.fixes_commuting_sink hab.symm hy,hy.1,?_⟩,hx,
    (mem_identityLocus_iff_fixed_and_zero _ _).mpr ⟨hbx,hbz⟩,hy⟩
  rw [hbz,zero_mul,sub_zero]
  exact mul_ne_zero hi (ne_of_gt hy.2)

end Trichotomy
