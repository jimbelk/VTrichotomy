import QuasiTreeConverse
import LamplighterAlgebra
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-! M9: algebraic implications of Corollary 1.2. These statements do not
depend on the Thompson action. -/
namespace Trichotomy

noncomputable def embeddingRangeEquiv {A H : Type*} [Group A] [Group H]
    (f : A →* H) (hf : Function.Injective f) : A ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict ⟨fun a b h => hf (congrArg Subtype.val h),
    fun x => by obtain ⟨a,ha⟩ := x.property; exact ⟨a,Subtype.ext ha⟩⟩

def NoInfiniteTorsion (H : Type*) [Group H] : Prop :=
  ∀ T : Subgroup H, (∀ t : T, IsOfFinOrder t) → Finite T

def AllAbelianVirtuallyCyclic (H : Type*) [Group H] : Prop :=
  ∀ A : Subgroup H, IsMulCommutative A → Group.IsVirtuallyCyclic A

theorem virtuallyFree_of_embedding {A H : Type*} [Group A] [Group H]
    (hH : Group.IsVirtuallyFree H) (h : EmbedsIn A H) : Group.IsVirtuallyFree A := by
  obtain ⟨f,hf⟩ := h
  exact (hH.subgroup f.range).of_mulEquiv (embeddingRangeEquiv f hf).symm

theorem virtuallyFree_noZ2 {H : Type*} [Group H] (hH : Group.IsVirtuallyFree H) :
    NoZ2 H := fun h => Group.not_isVirtuallyFree_multiplicative_prod_int
      (virtuallyFree_of_embedding hH h)

theorem virtuallyFree_noInfiniteTorsion {H : Type*} [Group H]
    (hH : Group.IsVirtuallyFree H) : NoInfiniteTorsion H := by
  obtain ⟨P,hPi,hPf⟩ := hH.exists_finiteIndex_isFreeGroup
  let _ : P.FiniteIndex := hPi
  let _ : IsFreeGroup P := hPf
  let _ : IsMulTorsionFree P :=
    (IsFreeGroup.mulEquiv P).symm.injective.isMulTorsionFree
      (IsFreeGroup.mulEquiv P).symm.toMonoidHom
  intro T ht
  exact finite_torsion_subgroup_of_finiteIndex P T ht

theorem virtuallyFree_allAbelianVirtuallyCyclic {H : Type*} [Group H]
    (hH : Group.IsVirtuallyFree H) : AllAbelianVirtuallyCyclic H := by
  intro A hA
  let _ : IsMulCommutative A := hA
  obtain ⟨P,hPi,hPf⟩ := (hH.subgroup A).exists_finiteIndex_isFreeGroup
  let _ : IsFreeGroup P := hPf
  exact ⟨P,IsFreeGroup.isCyclic_iff_isMulCommutative.mpr inferInstance,hPi⟩

theorem virtuallyFree_of_virtuallyCyclic {H : Type*} [Group H]
    (hH : Group.IsVirtuallyCyclic H) : Group.IsVirtuallyFree H := by
  obtain ⟨P,hPc,hPi⟩ := hH.exists_isCyclic_and_finiteIndex
  let _ : IsCyclic P := hPc
  let _ : P.FiniteIndex := hPi
  apply Group.IsVirtuallyFree.of_finiteIndex P
  rcases finite_or_infinite P with h | h
  · infer_instance
  · exact Group.isVirtuallyFree_multiplicative_int.of_mulEquiv intCyclicMulEquiv

theorem noPrimeLamplighter_of_noInfiniteTorsion {H : Type*} [Group H]
    (h : NoInfiniteTorsion H) : NoPrimeLamplighter H := by
  intro p hp he
  obtain ⟨T,hi,ht⟩ := infinite_torsion_of_primeLamplighter hp he
  exact hi.not_finite (h T ht)

/-- The lamp base embeds as an infinite *abelian* torsion subgroup. -/
theorem infinite_abelian_torsion_of_primeLamplighter {H : Type*} [Group H] {p : ℕ}
    (hp : p.Prime) (h : EmbedsIn (Lamplighter p) H) :
    ∃ T : Subgroup H, Infinite T ∧ IsMulCommutative T ∧ ∀ t : T, IsOfFinOrder t := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨hinf,hpow⟩ := primeLamplighter_base_torsion p hp
  let _ := hinf
  let B := RestrictedBase (Multiplicative (ZMod p)) (Multiplicative ℤ)
  let g : B →* H := f.comp SemidirectProduct.inl
  have hg : Function.Injective g := hf.comp SemidirectProduct.inl_injective
  let e := embeddingRangeEquiv g hg
  have hi : Infinite g.range := Infinite.of_injective e e.injective
  have hc : IsMulCommutative B := IsMulCommutative.of_comm fun a b => RestrictedBase.ext fun i => mul_comm _ _
  refine ⟨g.range,hi,e.isMulCommutative.mp hc,?_⟩
  intro t
  obtain ⟨b,hb⟩ := t.property
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp.pos,Subtype.ext ?_⟩
  change (t : H)^p = 1
  rw [← hb,← map_pow,hpow,map_one]

theorem allAbelianVirtuallyCyclic_noZ2 {H : Type*} [Group H]
    (hH : AllAbelianVirtuallyCyclic H) : NoZ2 H := by
  rintro ⟨f,hf⟩
  let e := embeddingRangeEquiv f hf
  have hc : IsMulCommutative f.range := e.isMulCommutative.mp inferInstance
  exact Group.not_isVirtuallyFree_multiplicative_prod_int
    ((virtuallyFree_of_virtuallyCyclic (hH f.range hc)).of_mulEquiv e.symm)

theorem allAbelianVirtuallyCyclic_noPrimeLamplighter {H : Type*} [Group H]
    (hH : AllAbelianVirtuallyCyclic H) : NoPrimeLamplighter H := by
  intro p hp h
  obtain ⟨T,hi,hc,ht⟩ := infinite_abelian_torsion_of_primeLamplighter hp h
  have hTF := virtuallyFree_of_virtuallyCyclic (hH T hc)
  let P : Subgroup T := ⊤
  have hP : Finite P := virtuallyFree_noInfiniteTorsion hTF P
    (fun t => P.subtype_injective.isOfFinOrder_iff.mp (ht t.val))
  exact hi.not_finite (Finite.of_equiv P Subgroup.topEquiv.toEquiv)

end Trichotomy
