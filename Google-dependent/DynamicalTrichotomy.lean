import FiniteTuple

/-! # M7: dynamical trichotomy

The first alternative is the finite ambient germ-kernel criterion. This
module does not import, assume, or use the Hume–Mackay geometric bridge.
-/
namespace Trichotomy
open Set

/-- Under the two algebraic exclusions a finitely generated subgroup of V
has an ambient Cantor point with finite identity-germ kernel. -/
theorem finite_germKernel_of_exclusions {G : Subgroup V} (hG : G.FG)
    (hZ : NoZ2 G) (hW : NoPrimeLamplighter G) :
    ∃ x : Cantor, Finite (germKernel G x) := by
  obtain ⟨L,hL,hBG⟩ := exists_boundedGeneration hG
  obtain ⟨r,hr,T,hT⟩ := hBG.exists_nonempty_finiteTuple hL hZ hW
  obtain ⟨x,_,hx⟩ := finite_tuple_reduction hG hZ (M := univ) isClosed_univ
    (fun _ _ _ => mem_univ _) ⟨r,hr,T,fun _ => mem_univ _,hT⟩
  exact ⟨x,hx⟩

/-- Target B: the unconditional dynamical trichotomy. The lamplighter is
the restricted wreath product already fixed in AlgebraicObstructions. -/
theorem dynamical_trichotomy {G : Subgroup V} (hG : G.FG) :
    (∃ x : Cantor, Finite (germKernel G x)) ∨
      EmbedsIn Z2 G ∨ (∃ p : ℕ, p.Prime ∧ EmbedsIn (Lamplighter p) G) := by
  classical
  by_cases hZ : NoZ2 G
  · by_cases hW : NoPrimeLamplighter G
    · exact Or.inl (finite_germKernel_of_exclusions hG hZ hW)
    · right
      right
      unfold NoPrimeLamplighter at hW
      push Not at hW
      exact hW
  · exact Or.inr (Or.inl (not_not.mp hZ))

/-- The nonempty closed invariant-set conclusion is also directly available
when the finite joint kernel comes from a set rather than an ordered tuple. -/
theorem finite_set_reduction {G : Subgroup V} (hG : G.FG) (hZ : NoZ2 G)
    {M P : Set Cantor} (hM : IsClosed M) (hMI : InvariantSet G M)
    (hP : P.Finite) (hPN : P.Nonempty) (hPM : P ⊆ M)
    (hK : Finite (jointKernel G (Subtype.val : P → Cantor))) :
    ∃ x ∈ M, Finite (germKernel G x) := by
  classical
  let _ := hP.to_subtype
  let e := Finite.equivFin P
  let T : Fin (Nat.card P) → Cantor := fun i => (e.symm i).val
  have hn : 0 < Nat.card P := by
    obtain ⟨x,hx⟩ := hPN
    let _ : Nonempty P := ⟨⟨x,hx⟩⟩
    exact Nat.card_pos
  have he : jointKernel G T = jointKernel G (Subtype.val : P → Cantor) := by
    ext g
    simp only [mem_jointKernel]
    refine ⟨fun h x => ?_,fun h i => h (e.symm i)⟩
    have hh := h (e x)
    change g ∈ germKernel G ((e.symm (e x)).val) at hh
    rwa [e.symm_apply_apply] at hh
  apply finite_tuple_reduction hG hZ hM hMI
  refine ⟨Nat.card P,hn,T,fun i => hPM (e.symm i).property,?_⟩
  rwa [he]

end Trichotomy
