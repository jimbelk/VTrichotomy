import M9FreeAction

/-! M9: final theorem 1.3, the five non-geometric conditions of Corollary
1.2, and the torsion-free consequence with the two obstructions excluded. -/
namespace Trichotomy
open Set

theorem finite_tuple_criterion {G : Subgroup V} (hG : G.FG) (hZ : NoZ2 G)
    {M : Set Cantor} (hM : IsClosed M) (hMI : InvariantSet G M)
    (h : ∃ r : ℕ, 0 < r ∧ ∃ T : Fin r → Cantor,
      (∀ i, T i ∈ M) ∧ Finite (jointKernel G T)) :
    (∃ x ∈ M, Finite (germKernel G x)) ∧ Group.IsVirtuallyFree G := by
  obtain ⟨x,hx,hk⟩ := finite_tuple_reduction hG hZ hM hMI h
  exact ⟨⟨x,hx,hk⟩,finite_germKernel_virtuallyFree hG hk⟩

theorem finite_set_criterion {G : Subgroup V} (hG : G.FG) (hZ : NoZ2 G)
    {M P : Set Cantor} (hM : IsClosed M) (hMI : InvariantSet G M)
    (hP : P.Finite) (hPN : P.Nonempty) (hPM : P ⊆ M)
    (hK : Finite (jointKernel G (Subtype.val : P → Cantor))) :
    (∃ x ∈ M, Finite (germKernel G x)) ∧ Group.IsVirtuallyFree G := by
  obtain ⟨x,hx,hk⟩ := finite_set_reduction hG hZ hM hMI hP hPN hPM hK
  exact ⟨⟨x,hx,hk⟩,finite_germKernel_virtuallyFree hG hk⟩

theorem virtuallyFree_iff_noZ2_noPrimeLamplighter {G : Subgroup V} (hG : G.FG) :
    Group.IsVirtuallyFree G ↔ NoZ2 G ∧ NoPrimeLamplighter G := by
  refine ⟨fun h => ⟨virtuallyFree_noZ2 h,
    noPrimeLamplighter_of_noInfiniteTorsion (virtuallyFree_noInfiniteTorsion h)⟩,?_⟩
  rintro ⟨hZ,hW⟩
  obtain ⟨x,hk⟩ := finite_germKernel_of_exclusions hG hZ hW
  exact finite_germKernel_virtuallyFree hG hk

theorem virtuallyFree_iff_noZ2_noInfiniteTorsion {G : Subgroup V} (hG : G.FG) :
    Group.IsVirtuallyFree G ↔ NoZ2 G ∧ NoInfiniteTorsion G :=
  ⟨fun h => ⟨virtuallyFree_noZ2 h,virtuallyFree_noInfiniteTorsion h⟩,
    fun h => (virtuallyFree_iff_noZ2_noPrimeLamplighter hG).mpr
      ⟨h.1,noPrimeLamplighter_of_noInfiniteTorsion h.2⟩⟩

theorem virtuallyFree_iff_allAbelianVirtuallyCyclic {G : Subgroup V} (hG : G.FG) :
    Group.IsVirtuallyFree G ↔ AllAbelianVirtuallyCyclic G :=
  ⟨virtuallyFree_allAbelianVirtuallyCyclic,
    fun h => (virtuallyFree_iff_noZ2_noPrimeLamplighter hG).mpr
      ⟨allAbelianVirtuallyCyclic_noZ2 h,allAbelianVirtuallyCyclic_noPrimeLamplighter h⟩⟩

theorem virtuallyFree_iff_exists_finite_germKernel {G : Subgroup V} (hG : G.FG) :
    Group.IsVirtuallyFree G ↔ ∃ x : Cantor, Finite (germKernel G x) :=
  ⟨fun h => let h' := (virtuallyFree_iff_noZ2_noPrimeLamplighter hG).mp h
      finite_germKernel_of_exclusions hG h'.1 h'.2,
    fun ⟨_,hk⟩ => finite_germKernel_virtuallyFree hG hk⟩

/-- The torsion-free subgroup dichotomy (free, or contains Z²). -/
theorem torsionFree_free_or_Z2 {G : Subgroup V} (hG : G.FG) [IsMulTorsionFree G] :
    IsFreeGroup G ∨ EmbedsIn Z2 G := by
  classical
  by_cases hZ : NoZ2 G
  · left
    have hT : NoInfiniteTorsion G := by
      intro T ht
      have hsub : Subsingleton T := ⟨fun a b =>
        ((ht a).eq_one').trans ((ht b).eq_one').symm⟩
      infer_instance
    obtain ⟨x,hk⟩ := finite_germKernel_of_exclusions hG hZ
      (noPrimeLamplighter_of_noInfiniteTorsion hT)
    exact isFreeGroup_of_torsionFree_finite_germKernel hG hk
  · exact Or.inr (not_not.mp hZ)

theorem torsionFree_subgroup_isFreeGroup_of_virtuallyFree {G : Subgroup V} (hG : G.FG)
    [IsMulTorsionFree G] (hv : Group.IsVirtuallyFree G) : IsFreeGroup G := by
  obtain ⟨x,hk⟩ := (virtuallyFree_iff_exists_finite_germKernel hG).mp hv
  exact isFreeGroup_of_torsionFree_finite_germKernel hG hk

/-- A finitely generated torsion-free, nonfree group without Z² cannot
embed in V. This is a purely algebraic route to the surface corollary. -/
theorem not_embedsIn_V_of_noZ2_torsionFree_notFree {H : Type*} [Group H]
    [Group.FG H] [IsMulTorsionFree H] (hZ : NoZ2 H) (hF : ¬ IsFreeGroup H) :
    ¬ EmbedsIn H V := by
  rintro ⟨f,hf⟩
  let e := embeddingRangeEquiv f hf
  let _ : Group.FG f.range := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  let _ : IsMulTorsionFree f.range := e.symm.injective.isMulTorsionFree e.symm.toMonoidHom
  rcases torsionFree_free_or_Z2 ((Group.fg_iff_subgroup_fg f.range).mp inferInstance) with h | h
  · let _ := h
    exact hF (IsFreeGroup.ofMulEquiv e.symm)
  · obtain ⟨g,hg⟩ := h
    exact hZ ⟨e.symm.toMonoidHom.comp g,e.symm.injective.comp hg⟩

end Trichotomy
