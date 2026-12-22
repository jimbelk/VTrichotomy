import M9FiniteTorsion
import PaperLib.Geometry.Group.HyperbolicCentralizers
import M9VirtuallyFreeHyperbolic

/-! M9: word hyperbolicity and its two obstructions. -/
namespace Trichotomy
open Set TauCeti

/-- The centralizer of the image of a nonidentity element of Z² is virtually
cyclic; the entire embedded Z² lies in that centralizer, a contradiction. -/
theorem wordHyperbolic_noZ2 {H : Type*} [Group H]
    (hH : IsWordHyperbolicGroup H) : NoZ2 H := by
  rintro ⟨f,hf⟩
  let a : Z2 := Multiplicative.ofAdd (1,0)
  have ha : a ≠ 1 := by decide
  have hia : ¬ IsOfFinOrder a := not_isOfFinOrder_of_isMulTorsionFree ha
  have hi : ¬ IsOfFinOrder (f a) := fun h => hia (hf.isOfFinOrder_iff.mp h)
  let A := Subgroup.centralizer ({f a} : Set H)
  let _ : Group.IsVirtuallyCyclic A := hH.isVirtuallyCyclic_centralizer hi
  have hmem (x : Z2) : f x ∈ A := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy,← map_mul,← map_mul,mul_comm]
  let g : Z2 →* A := f.codRestrict A hmem
  have hg : Function.Injective g := fun x y h => hf (congrArg Subtype.val h)
  exact Group.not_isVirtuallyFree_multiplicative_prod_int
    (virtuallyFree_of_virtuallyCyclic (Group.IsVirtuallyCyclic.of_injective g hg))

theorem wordHyperbolic_noPrimeLamplighter {H : Type*} [Group H]
    (hH : IsWordHyperbolicGroup H) : NoPrimeLamplighter H := by
  intro p hp h
  obtain ⟨T,hi,hc,ht⟩ := infinite_abelian_torsion_of_primeLamplighter hp h
  obtain ⟨M,_,hM⟩ := hH.exists_card_le_of_finite
  obtain ⟨P,hP,hcard⟩ := arbitrarily_large_finite_subgroups_of_infinite_abelian_torsion T hi hc ht (M+1)
  have := hM P hP
  omega

end Trichotomy
