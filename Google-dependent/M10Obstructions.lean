import M10Determinant
import M9CorollariesCore

/-! Proposition 9.4. -/
namespace Trichotomy
open Set
open scoped Pointwise commutatorElement

def TrapWitness (s t : V) (W : Set Cantor) : Prop :=
  s ≠ 1 ∧ IsClopen W ∧ Disjoint (ThompsonGroupV.clopenSupport s) W ∧
  MapsTo (t • ·) (ThompsonGroupV.clopenSupport s) W ∧ MapsTo (t • ·) W W

theorem TrapWitness.not_virtuallyFree {G : Subgroup V} {s t : G} {W : Set Cantor}
    (h : TrapWitness s t W) : ¬ Group.IsVirtuallyFree G := by
  rintro hv
  obtain ⟨hne,_,hd,hs,ht⟩ := h
  have hw := wandering_of_trapping t hd hs ht
  have hsup : SupportedIn s (ThompsonGroupV.clopenSupport (s : V)) :=
    fun _ hx => smul_eq_of_mem_identityLocus hx
  by_cases hf : IsOfFinOrder s
  · obtain ⟨p,hp,he⟩ := wandering_embedsPrimeLamplighter hsup hw
      (fun he => hne (congrArg Subtype.val he)) hf
    exact noPrimeLamplighter_of_noInfiniteTorsion (virtuallyFree_noInfiniteTorsion hv) p hp he
  · exact virtuallyFree_noZ2 hv (wandering_embedsZ2 hsup hw hf)

theorem TrapWitness.power {s t : V} {W : Set Cantor} (h : TrapWitness s t W)
    {k : ℕ} (hk : s^k ≠ 1) : TrapWitness (s^k) t W := by
  have hs : ThompsonGroupV.clopenSupport (s^k) ⊆ ThompsonGroupV.clopenSupport s := by
    intro x hx
    by_contra hn
    exact (identityLocus_of_open_fix (isClopen_identityLocus s).isOpen
      (fun _ hz => pow_smul_of_fixed (smul_eq_of_mem_identityLocus hz) k) hn) hx
  exact ⟨hk,h.2.1,h.2.2.1.mono_left hs,fun _ hx => h.2.2.2.1 (hs hx),h.2.2.2.2⟩

/-- Isolate the exact endpoint hypothesis used by the finite-cover argument. -/
theorem BoundedGeneration.finite_jointKernel_of_endpoint_eq {G : Subgroup V} {L : ℕ}
    (h : BoundedGeneration G L) (hL : 0 < L)
    (he : ∀ a : G, Pure (a : V) → a ≠ 1 →
      endpointKernel G a = pointwiseFixer G (identityLocus (a : V))ᶜ) :
    ∃ P : Set Cantor, P.Finite ∧ P.Nonempty ∧
      Finite (jointKernel G (fun x : P => x.val)) := by
  classical
  obtain ⟨t,ht⟩ := h.finite_globalActive_cover hL
  let Q : Set Cantor := ⋃ a ∈ t, activeFixed a.val
  have hQ : Q.Finite := t.finite_toSet.biUnion fun a _ => activeFixed_finite _
  let P := insert (fun _ : ℕ => false) Q
  have hP : P.Finite := hQ.insert _
  have hnP : P.Nonempty := ⟨_,mem_insert _ _⟩
  let K := jointKernel G (fun x : P => x.val)
  have hfix (g : K) : ∀ x ∈ globalActive G, ((g : G) : V) • x = x := by
    intro x hx
    rw [ht] at hx
    obtain ⟨a,hat,hxa⟩ := mem_iUnion₂.mp hx
    let a' : G := ⟨a.val,a.property.1⟩
    have hg : (g : G) ∈ endpointKernel G a' := by
      apply mem_endpointKernel.mpr
      intro y hy
      have hyp : y ∈ P := mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨a,hat,hy⟩)
      exact mem_jointKernel.mp g.property ⟨y,hyp⟩
    rw [he a' a.property.2.1 (fun he => a.property.2.2 (congrArg Subtype.val he))] at hg
    exact hg x hxa
  let R := (neutralRestriction G).range
  let _ : Finite R := h.finite_neutralRestriction_range hL
  let f : K → R := fun g => ⟨neutralRestriction G g,⟨g,rfl⟩⟩
  have hf : Function.Injective f := by
    intro g g' he
    apply Subtype.ext
    apply Subtype.ext
    apply FaithfulSMul.eq_of_smul_eq_smul (α := Cantor)
    intro x
    by_cases hx : x ∈ globalNeutral G
    · have he' : neutralRestriction G g = neutralRestriction G g' := congrArg Subtype.val he
      exact congrArg (fun e : Equiv.Perm (globalNeutral G) => (e ⟨x,hx⟩ : Cantor)) he'
    · exact (hfix g x hx).trans (hfix g' x hx).symm
  exact ⟨P,hP,hnP,Finite.of_injective f hf⟩


theorem prime_derived_trap {G : Subgroup V} (hG : G.FG)
    (hz : NoZ2 G) (hv : ¬ Group.IsVirtuallyFree G) :
    ∃ s t : G, ∃ W : Set Cantor, TrapWitness s t W ∧ (s : V) ∈ ⁅G,G⁆ ∧ (orderOf s).Prime := by
  classical
  have he : ¬ ∀ a : G, Pure (a : V) → a ≠ 1 →
      endpointKernel G a = pointwiseFixer G (identityLocus (a : V))ᶜ := by
    intro h
    obtain ⟨L,hL,hb⟩ := exists_boundedGeneration hG
    obtain ⟨P,hP,hne,hk⟩ := hb.finite_jointKernel_of_endpoint_eq hL h
    exact hv (finite_set_criterion hG hz isClosed_univ (fun _ _ _ => mem_univ _)
      hP hne (subset_univ _) hk).2
  push Not at he
  obtain ⟨a,ha,hne,he⟩ := he
  obtain ⟨w,t,hw,hn,W,hW,hd,hs,ht,_⟩ := (exact_endpointKernel hz ha hne).resolve_left he
  have hsup : SupportedIn w (ThompsonGroupV.clopenSupport (w : V)) :=
    fun _ hx => smul_eq_of_mem_identityLocus hx
  have hf : IsOfFinOrder w := by
    by_contra hu
    exact hz (wandering_embedsZ2 hsup (wandering_of_trapping t hd hs ht) hu)
  obtain ⟨p,k,hp,_,ho⟩ := exists_prime_order_pow hn hf
  have ht' : TrapWitness w t W := ⟨fun h => hn (Subtype.ext h),hW,hd,hs,ht⟩
  have hne' : w^k ≠ 1 := fun hh => hp.ne_one (ho.symm.trans (orderOf_eq_one_iff.mpr hh))
  exact ⟨w^k,t,W,ht'.power (fun h => hne' (Subtype.ext h)),Subgroup.pow_mem _ hw k,ho.symm ▸ hp⟩

theorem finite_geometric_obstructions {G : Subgroup V} (hG : G.FG) :
    ¬ Group.IsVirtuallyFree G ↔
      (∃ a b : G, ∃ x y : Cantor, DetWitness a b x y) ∨
      (∃ s t : G, ∃ W : Set Cantor, TrapWitness s t W) := by
  constructor
  · intro hn
    by_cases hz : NoZ2 G
    · obtain ⟨s,t,W,h,_⟩ := prime_derived_trap hG hz hn
      exact .inr ⟨s,t,W,h⟩
    · obtain ⟨a,b,x,y,h,_⟩ := exists_triangular_witness (not_not.mp hz)
      exact .inl ⟨a,b,x,y,h⟩
  · rintro (⟨a,b,x,y,h⟩ | ⟨s,t,W,h⟩) hv
    · exact virtuallyFree_noZ2 hv h.embeds
    · exact h.not_virtuallyFree hv

end Trichotomy
