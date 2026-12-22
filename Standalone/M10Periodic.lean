import DynamicalTrichotomy

/-! Section 9, Lemma 9.1. -/
namespace Trichotomy
open Set Filter Topology

theorem finite_germKernel_orbitClosure {G : Subgroup V} {x y : Cantor}
    (hx : Finite (germKernel G x)) (h : y ∈ closure (Set.range fun g : G => (g : V) • x)) :
    Finite (germKernel G y) := by
  let c : Cantor → Fin 1 → Cantor := fun z _ => z
  have hc : Continuous c := continuous_pi fun _ => continuous_id
  have hm : c y ∈ closure (tupleOrbit G (c x)) := by
    apply closure_mono _ (image_closure_subset_closure_image hc (mem_image_of_mem c h))
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨g,rfl⟩
  have hf : Finite (jointKernel G (c x)) := by rw [jointKernel_singleton_eq]; exact hx
  have hh := (jointKernel_persistence hm hf).1
  rw [jointKernel_singleton_eq] at hh
  exact hh

theorem periodic_germ_witness {G : Subgroup V} (hG : G.FG) {x : Cantor}
    (hx : Finite (germKernel G x)) :
    ∃ y : Cantor, EventuallyPeriodic y ∧ Finite (germKernel G y) := by
  by_cases hn : x ∈ globalNeutral G
  · have hu : globalNeutral G = univ := by
      apply Set.eq_univ_of_forall
      intro y
      apply mem_globalNeutral.mpr
      intro a ha hp
      let g : G := ⟨a,ha⟩
      let k : germKernel G x := ⟨g,mem_globalNeutral.mp hn a ha hp⟩
      let _ := hx
      obtain ⟨n,hpos,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite k)
      have he' : a^n = 1 := congrArg (fun z : germKernel G x => ((z : G) : V)) he
      rw [hp.eq_one_of_pow_eq_one hpos he']
      exact (branch_one _).mem_identityLocus (mem_prefix y 0)
    obtain ⟨L,hL,hb⟩ := exists_boundedGeneration hG
    let _ := hb.finite_of_globalNeutral_univ hL hu
    exact ⟨fun _ => false,⟨0,1,by decide,fun _ _ => rfl⟩,inferInstance⟩
  rw [mem_globalNeutral] at hn
  push Not at hn
  obtain ⟨a,ha,hp,hact⟩ := hn
  by_cases hs : x ∈ sources a
  · exact ⟨x,activeFixed_eventuallyPeriodic (sources_subset_activeFixed _ hs),hx⟩
  obtain ⟨q,hq,hl⟩ := hp.forward_limit hact hs
  refine ⟨q,activeFixed_eventuallyPeriodic (sinks_subset_activeFixed _ hq),
    finite_germKernel_orbitClosure hx ?_⟩
  exact mem_closure_of_tendsto hl (Eventually.of_forall fun n => ⟨⟨a^n,G.pow_mem ha n⟩,rfl⟩)

theorem periodic_trivial_germ_witness {G : Subgroup V} (hG : G.FG)
    [IsMulTorsionFree G] {x : Cantor} (hx : Finite (germKernel G x)) :
    ∃ y : Cantor, EventuallyPeriodic y ∧ germKernel G y = ⊥ := by
  obtain ⟨y,hy,hf⟩ := periodic_germ_witness hG hx
  refine ⟨y,hy,eq_bot_iff.mpr fun g hg => ?_⟩
  let _ := hf
  exact congrArg Subtype.val (isOfFinOrder_of_finite (⟨g,hg⟩ : germKernel G y)).eq_one'

end Trichotomy
