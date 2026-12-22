import WanderingSupport
import FiniteIndexAlgebra

namespace Trichotomy
open Set
open scoped Pointwise

/-- Coordinatewise change of lamp group preserves finite support. -/
def restrictedBaseCongr {A B I : Type*} [Group A] [Group B] (e : A ≃* B) :
    RestrictedBase A I ≃* RestrictedBase B I where
  toFun f := ⟨fun i => e ((f : I → A) i),by
    have he : Function.mulSupport (fun i => e ((f : I → A) i)) =
        Function.mulSupport (f : I → A) := by
      ext i
      simp [Function.mulSupport,e.map_eq_one_iff]
    change (Function.mulSupport _).Finite
    rw [he]
    exact f.property⟩
  invFun f := ⟨fun i => e.symm ((f : I → B) i),by
    have he : Function.mulSupport (fun i => e.symm ((f : I → B) i)) =
        Function.mulSupport (f : I → B) := by
      ext i
      simp [Function.mulSupport,e.symm.map_eq_one_iff]
    change (Function.mulSupport _).Finite
    rw [he]
    exact f.property⟩
  left_inv f := RestrictedBase.ext fun i => e.symm_apply_apply _
  right_inv f := RestrictedBase.ext fun i => e.apply_symm_apply _
  map_mul' f g := RestrictedBase.ext fun i => e.map_mul _ _

/-- The restricted wreath functor respects a lamp-group isomorphism. -/
def restrictedWreathLampCongr {A B Γ I : Type*} [Group A] [Group B] [Group Γ]
    [MulAction Γ I] (e : A ≃* B) :
    RestrictedWreathProduct A Γ I ≃* RestrictedWreathProduct B Γ I :=
  SemidirectProduct.congr (restrictedBaseCongr e) (MulEquiv.refl Γ) (by
    intro g
    ext f i
    rfl)

/-- Explicit C_m ≀ Z identification in Lemma 5.1, with m = orderOf s.
This strengthens the prime-lamplighter embedding to an isomorphism in
the full finite-order case. -/
theorem wandering_finite_cyclic_iso {H X : Type*}
    [Group H] [MulAction H X] [FaithfulSMul H X]
    {s t : H} {S : Set X} (hs : SupportedIn s S) (hne : s ≠ 1)
    (hw : ∀ i j : ℤ, i ≠ j → Disjoint (t^i • S) (t^j • S))
    (_hf : IsOfFinOrder s) :
    Nonempty (Lamplighter (orderOf s) ≃* Subgroup.closure ({s,t} : Set H)) := by
  obtain ⟨e⟩ := wandering_cyclic_subgroup_iso hs hne hw
  let f : Multiplicative (ZMod (orderOf s)) ≃* Subgroup.zpowers s := by
    have f := zmodCyclicMulEquiv (show IsCyclic (Subgroup.zpowers s) by infer_instance)
    rw [Nat.card_zpowers] at f
    exact f
  exact ⟨(restrictedWreathLampCongr f).trans e⟩

/-- The base of a prime lamplighter is infinite and all of its elements
have finite order, in fact their p-th power is the identity. -/
theorem primeLamplighter_base_torsion (p : ℕ) (hp : p.Prime) :
    Infinite (RestrictedBase (Multiplicative (ZMod p)) (Multiplicative ℤ)) ∧
      ∀ a : RestrictedBase (Multiplicative (ZMod p)) (Multiplicative ℤ), a^p = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨?_,?_⟩
  · apply not_finite_iff_infinite.mp
    intro h
    rcases RestrictedBase.finite_iff.mp h with hs | he | ⟨_,hfin⟩
    · exact false_of_nontrivial_of_subsingleton (Multiplicative (ZMod p))
    · exact he.elim 1
    · exact (Infinite.not_finite (α := Multiplicative ℤ)) hfin
  · intro a
    apply RestrictedBase.ext
    intro i
    change ((a : Multiplicative ℤ → Multiplicative (ZMod p)) i)^p = 1
    change p • ((a : Multiplicative ℤ → Multiplicative (ZMod p)) i).toAdd = 0
    simp [nsmul_eq_mul]

/-- Every embedding of a prime lamplighter gives an infinite torsion subgroup
of the target. -/
theorem infinite_torsion_of_primeLamplighter {H : Type*} [Group H] {p : ℕ}
    (hp : p.Prime) (h : EmbedsIn (Lamplighter p) H) :
    ∃ T : Subgroup H, Infinite T ∧ ∀ t : T, IsOfFinOrder t := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨hinf,hpow⟩ := primeLamplighter_base_torsion p hp
  let _ := hinf
  let B := RestrictedBase (Multiplicative (ZMod p)) (Multiplicative ℤ)
  let g : B →* H := f.comp SemidirectProduct.inl
  have hg : Function.Injective g := hf.comp SemidirectProduct.inl_injective
  let T := g.range
  let e : B → T := fun b => ⟨g b,⟨b,rfl⟩⟩
  have he : Function.Injective e := fun a b h => hg (congrArg Subtype.val h)
  have hi : Infinite T := Infinite.of_injective e he
  refine ⟨T,hi,?_⟩
  intro t
  obtain ⟨b,hb⟩ := t.property
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp.pos,Subtype.ext ?_⟩
  change (t : H)^p = 1
  rw [← hb,← map_pow,hpow,map_one]

/-- A torsion-free finite-index subgroup excludes all prime lamplighters. -/
theorem noPrimeLamplighter_of_finiteIndex_torsionFree {H : Type*} [Group H]
    (P : Subgroup H) [P.FiniteIndex] [IsMulTorsionFree P] : NoPrimeLamplighter H := by
  intro p hp h
  obtain ⟨T,hi,ht⟩ := infinite_torsion_of_primeLamplighter hp h
  exact hi.not_finite (finite_torsion_subgroup_of_finiteIndex P T ht)

end Trichotomy
