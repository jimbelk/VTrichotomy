import NeutralRestriction
import PaperLib.GroupTheory.Geometric.WreathProduct.Basic
import PaperLib.GroupTheory.Automorphism.SubgroupExtension
import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
import Mathlib.GroupTheory.Schreier

/-! # Algebraic obstruction interfaces
The restricted (not unrestricted) wreath product is PaperLib's existing
standard restricted wreath product. All embeddings are actual injective
group homomorphisms.
-/
namespace Trichotomy
open Set
open scoped Pointwise

/-- An abstract group embeds in another. -/
def EmbedsIn (A H : Type*) [Group A] [Group H] : Prop :=
  ∃ f : A →* H, Function.Injective f

abbrev Z2 := Multiplicative (ℤ × ℤ)
abbrev Lamplighter (p : ℕ) :=
  StandardRestrictedWreathProduct (Multiplicative (ZMod p)) (Multiplicative ℤ)

def NoZ2 (H : Type*) [Group H] : Prop := ¬ EmbedsIn Z2 H
def NoPrimeLamplighter (H : Type*) [Group H] : Prop :=
  ∀ p : ℕ, p.Prime → ¬ EmbedsIn (Lamplighter p) H

theorem EmbedsIn.trans {A B C : Type*} [Group A] [Group B] [Group C]
    (h : EmbedsIn A B) (h' : EmbedsIn B C) : EmbedsIn A C := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := h'
  exact ⟨g.comp f,hg.comp hf⟩

/-- The homomorphism determined by two commuting elements. -/
def commutingZ2Hom {H : Type*} [Group H] (a b : H) (h : Commute a b) : Z2 →* H where
  toFun x := a ^ x.toAdd.1 * b ^ x.toAdd.2
  map_one' := by change a^(0 : ℤ)*b^(0 : ℤ)=1; simp
  map_mul' x y := by
    change a^(x.toAdd.1+y.toAdd.1)*b^(x.toAdd.2+y.toAdd.2)=
      (a^x.toAdd.1*b^x.toAdd.2)*(a^y.toAdd.1*b^y.toAdd.2)
    rw [zpow_add,zpow_add]
    have hc := (h.zpow_zpow y.toAdd.1 x.toAdd.2).eq
    rw [mul_assoc, ← mul_assoc (a^y.toAdd.1),hc,mul_assoc]
    simp only [mul_assoc]

theorem embedsZ2_of_commuting_relation {H : Type*} [Group H] {a b : H} (h : Commute a b)
    (hrel : ∀ m n : ℤ, a^m * b^n = 1 → m = 0 ∧ n = 0) : EmbedsIn Z2 H := by
  let f := commutingZ2Hom a b h
  refine ⟨f, ?_⟩
  apply (MonoidHom.ker_eq_bot_iff f).mp
  apply eq_bot_iff.mpr
  intro x hx
  have he : a^x.toAdd.1 * b^x.toAdd.2 = 1 := hx
  obtain ⟨hm,hn⟩ := hrel _ _ he
  change x.toAdd = (0,0)
  exact Prod.ext hm hn

theorem embedsZ2_of_commuting_disjoint {H : Type*} [Group H] {a b : H} (h : Commute a b)
    (ha : ¬ IsOfFinOrder a) (hb : ¬ IsOfFinOrder b)
    (hd : Disjoint (Subgroup.zpowers a) (Subgroup.zpowers b)) : EmbedsIn Z2 H := by
  apply embedsZ2_of_commuting_relation h
  intro m n he
  have hab : a^m = b^(-n) := by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left he
  have hmem : a^m ∈ Subgroup.zpowers a ⊓ Subgroup.zpowers b :=
    ⟨Subgroup.zpow_mem_zpowers _ _,hab ▸ Subgroup.zpow_mem_zpowers _ _⟩
  have hm : a^m = 1 := by
    have := hd.le_bot hmem
    exact this
  have hn : b^n = 1 := by simpa [hm] using he
  exact ⟨injective_zpow_iff_not_isOfFinOrder.mpr ha (by simpa using hm),
    injective_zpow_iff_not_isOfFinOrder.mpr hb (by simpa using hn)⟩

/-- Nontrivial finite-order elements have a prime-order positive power. -/
theorem exists_prime_order_pow {H : Type*} [Group H] {g : H} (hg : g ≠ 1)
    (hf : IsOfFinOrder g) : ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ orderOf (g^k) = p := by
  have h0 := orderOf_pos_iff.mpr hf
  have h1 : orderOf g ≠ 1 := fun hh => hg (orderOf_eq_one_iff.mp hh)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
  refine ⟨p,orderOf g/p,hp,?_,orderOf_pow_orderOf_div h0.ne' hd⟩
  exact Nat.div_pos (Nat.le_of_dvd h0 hd) hp.pos

/-- An infinite-order element has nonzero exponent only when its power is nonidentity. -/
theorem zpow_eq_one_of_infinite_iff {H : Type*} [Group H] {g : H} (hg : ¬ IsOfFinOrder g)
    {n : ℤ} : g^n = 1 ↔ n = 0 := by
  constructor
  · intro hn
    exact (injective_zpow_iff_not_isOfFinOrder.mpr hg) (by simpa using hn)
  · rintro rfl; simp

/-- Finite kernel and cyclic image imply virtual cyclicity, by lifting a generator
and showing the kernel surjects onto the cosets of the generated subgroup. -/
theorem virtuallyCyclic_of_finite_ker_to_cyclic {H C : Type*} [Group H] [Group C]
    (f : H →* C) [IsCyclic C] (hk : Finite f.ker) : Group.IsVirtuallyCyclic H := by
  let _ : Finite f.ker := hk
  let _ : IsCyclic f.range := inferInstance
  obtain ⟨r,hr⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (show IsCyclic f.range by infer_instance)
  obtain ⟨g,hg⟩ := r.property
  let P := Subgroup.zpowers g
  let F : f.ker → H ⧸ P := fun k => k.val
  have hs : Function.Surjective F := by
    intro q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective (s := P) q
    have hx : (⟨f x,⟨x,rfl⟩⟩ : f.range) ∈ Subgroup.zpowers r := by rw [hr]; trivial
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hn' : (f g)^n = f x := by
      have hh := congrArg Subtype.val hn
      simpa only [Subgroup.coe_zpow,← hg] using hh
    let k := x * (g^n)⁻¹
    have hk' : k ∈ f.ker := by
      change f (x*(g^n)⁻¹) = 1
      rw [map_mul,map_inv,map_zpow,hn',mul_inv_cancel]
    refine ⟨⟨k,hk'⟩,?_⟩
    change (k : H ⧸ P) = (x : H ⧸ P)
    apply QuotientGroup.eq.mpr
    have he : k⁻¹*x = g^n := by dsimp [k]; group
    rw [he]
    exact Subgroup.zpow_mem_zpowers _ _
  let _ : Finite (H ⧸ P) := Finite.of_surjective F hs
  exact ⟨P,inferInstance,Subgroup.finiteIndex_of_finite_quotient⟩

theorem virtuallyCyclic_of_finite_ker_to_int {H : Type*} [Group H]
    (f : H →* Multiplicative ℤ) (hk : Finite f.ker) : Group.IsVirtuallyCyclic H :=
  virtuallyCyclic_of_finite_ker_to_cyclic f hk

/-- Finite-index finite-generation transfer in the upward direction. -/
theorem fg_of_fg_finiteIndex {H : Type*} [Group H] (P : Subgroup H)
    [P.FiniteIndex] (hP : Group.FG P) : Group.FG H := by
  have : Finite (H ⧸ P) := Subgroup.finite_quotient_of_finiteIndex
  choose s hs using QuotientGroup.mk_surjective (s := P)
  obtain ⟨S,hS,hfin⟩ := Group.fg_iff.mp hP
  let T : Set H := (P.subtype '' S) ∪ Set.range s
  refine Group.fg_iff.mpr ⟨T,eq_top_iff.mpr ?_,(hfin.image P.subtype).union (Set.finite_range s)⟩
  let K := Subgroup.closure T
  have hPK : P ≤ K := by
    have hsub : Subgroup.closure S ≤ K.comap P.subtype := by
      rw [Subgroup.closure_le]
      exact fun x hx => Subgroup.subset_closure (Or.inl ⟨x,hx,rfl⟩)
    rw [hS] at hsub
    exact fun x hx => hsub (Subgroup.mem_top (⟨x,hx⟩ : P))
  intro g _
  have hrel : (s (g : H ⧸ P))⁻¹ * g ∈ P := QuotientGroup.eq.mp (hs (g : H ⧸ P))
  have hsK : s (g : H ⧸ P) ∈ K := Subgroup.subset_closure (Or.inr ⟨(g : H ⧸ P),rfl⟩)
  simpa [mul_assoc] using K.mul_mem hsK (hPK hrel)

theorem fg_of_isCyclic (H : Type*) [Group H] (hc : IsCyclic H) : Group.FG H := by
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hc
  refine Group.fg_iff.mpr ⟨{g},?_,Set.finite_singleton _⟩
  rwa [← Subgroup.zpowers_eq_closure]

/-- Every infinite virtually cyclic group has a characteristic infinite cyclic
subgroup of finite index. PaperLib's finite-index characteristic-core theorem
discharges exactly the fixed-index intersection argument. -/
theorem exists_characteristic_infinite_cyclic {H : Type*} [Group H] [Infinite H]
    (h : Group.IsVirtuallyCyclic H) :
    ∃ P : Subgroup H, P.Characteristic ∧ P.FiniteIndex ∧ IsCyclic P ∧ Infinite P := by
  obtain ⟨P,hcyc,hindex⟩ := h.exists_isCyclic_and_finiteIndex
  let _ : P.FiniteIndex := hindex
  let _ : Group.FG H := fg_of_fg_finiteIndex P (fg_of_isCyclic P hcyc)
  let Q := P.characteristicCore
  have hQ : Q.FiniteIndex := inferInstance
  let _ : IsCyclic P := hcyc
  have hc : IsCyclic Q := Subgroup.isCyclic_of_le P.characteristicCore_le
  have hinf : Infinite Q := by
    by_contra hn
    have hfin : Finite Q := not_infinite_iff_finite.mp hn
    have hfinH : Finite H := (Subgroup.finite_iff_finite_and_finiteIndex Q).mpr ⟨hfin,hQ⟩
    exact (not_infinite_iff_finite.mpr hfinH) (inferInstance : Infinite H)
  exact ⟨Q,inferInstance,hQ,hc,hinf⟩

/-- Integer-power displacement at a fixed ray. -/
theorem displacement_zpow_of_fixed {g : V} {x : Cantor} (hf : g • x = x) (n : ℤ) :
    displacement (g^n) x = n * displacement g x := by
  cases n with
  | ofNat n =>
    change displacement (g ^ (n : ℤ)) x = (n : ℤ) * displacement g x
    rw [zpow_natCast,displacement_pow_of_fixed hf]
  | negSucc n =>
    have hfix := pow_smul_of_fixed hf (n+1)
    have hdisp := displacement_inv_image (g^(n+1)) x
    rw [hfix,displacement_pow_of_fixed hf] at hdisp
    change displacement (g ^ (-(↑(n+1) : ℤ))) x = -(↑(n+1) : ℤ) * displacement g x
    rw [zpow_neg,zpow_natCast,hdisp]
    ring

theorem Pure.not_isOfFinOrder_of_ne_one {g : V} (hp : Pure g) (hg : g ≠ 1) :
    ¬ IsOfFinOrder g := by
  intro hf
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  exact hg (hp.eq_one_of_pow_eq_one hn he)

end Trichotomy
