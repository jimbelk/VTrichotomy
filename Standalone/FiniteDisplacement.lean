import AlgebraicObstructions
import Mathlib.GroupTheory.CosetCover

/-! # Finite-set displacement (qualitative)
Neumann's finite coset cover lemma yields the unbounded form directly, including
groups that are not finitely generated. -/
namespace Trichotomy
open Set
open scoped Pointwise

theorem finiteSet_displacement_on {H X : Type*} [Group H] [MulAction H X]
    {E F : Set X} (hinf : ∀ x ∈ E, (MulAction.orbit H x).Infinite)
    (hE : E.Finite) (hF : F.Finite) :
    ∃ t : H, Disjoint (t • E) F := by
  classical
  by_contra! h
  let K := {p : X × X | p.1 ∈ E ∧ p.2 ∈ F ∧ ∃ g : H, g • p.1 = p.2}
  have hK : K.Finite := (hE.prod hF).subset fun p hp => ⟨hp.1,hp.2.1⟩
  let _ : Fintype K := hK.fintype
  let g : K → H := fun p => Classical.choose p.property.2.2
  let S : K → Subgroup H := fun p => MulAction.stabilizer H p.val.1
  have hg (p : K) : g p • p.val.1 = p.val.2 := Classical.choose_spec p.property.2.2
  have hcov : ⋃ i ∈ (Finset.univ : Finset K), g i • (S i : Set H) = univ := by
    refine eq_univ_iff_forall.mpr fun t => ?_
    obtain ⟨y,hy⟩ := not_disjoint_iff.mp (h t)
    obtain ⟨x,hx,rfl⟩ := hy.1
    let p : K := ⟨(x,t • x), hx,hy.2,⟨t,rfl⟩⟩
    refine mem_iUnion₂.mpr ⟨p,Finset.mem_univ _,?_⟩
    rw [mem_leftCoset_iff]
    change ((g p)⁻¹ * t) • p.val.1 = p.val.1
    rw [mul_smul]
    have he := hg p
    change g p • x = t • x at he
    change (g p)⁻¹ • (t • x) = x
    rw [← he,inv_smul_smul]
  obtain ⟨p,_,hp,_⟩ := Subgroup.exists_index_le_card_of_leftCoset_cover hcov
  have hzero : (S p).index = 0 := by
    change (MulAction.stabilizer H p.val.1).index = 0
    rw [MulAction.index_stabilizer,(hinf _ p.property.1).ncard]
  exact hp.index_ne_zero hzero

theorem finiteSet_displacement {H X : Type*} [Group H] [MulAction H X]
    (hinf : ∀ x : X, (MulAction.orbit H x).Infinite)
    {E F : Set X} (hE : E.Finite) (hF : F.Finite) :
    ∃ t : H, Disjoint (t • E) F :=
  finiteSet_displacement_on (fun x _ => hinf x) hE hF

end Trichotomy
