import AlgebraicObstructions

namespace Trichotomy
open Set
open scoped Pointwise

/-- The diagonal orbit of a tuple, without converting its coordinates to a set. -/
def tupleOrbit (G : Subgroup V) {ι : Type*} (T : ι → Cantor) : Set (ι → Cantor) :=
  range fun g : G => fun i => (g : V) • T i

/-- Every finite family in the new kernel injects into the old kernel by a
single conjugation. This is the open-neighborhood argument in Lemma 5.3. -/
theorem jointKernel_finiteFamily_embedding {G : Subgroup V} {ι J : Type*}
    [Finite ι] [Finite J] {T T' : ι → Cantor}
    (hT : T' ∈ closure (tupleOrbit G T)) (f : J → jointKernel G T')
    (hf : Function.Injective f) : Nonempty (J ↪ jointKernel G T) := by
  let U : Set (ι → Cantor) := ⋂ i : ι, ⋂ j : J,
    (fun Y : ι → Cantor => Y i) ⁻¹' identityLocus ((f j : G) : V)
  have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j =>
      (isClopen_identityLocus _).isOpen.preimage (continuous_apply i)
  have hu : T' ∈ U := by
    refine mem_iInter.mpr fun i => mem_iInter.mpr fun j => ?_
    exact mem_jointKernel.mp (f j).property i
  obtain ⟨Y,hYu,hY⟩ := (mem_closure_iff.mp hT) U ho hu
  obtain ⟨g,rfl⟩ := hY
  let conj : J → jointKernel G T := fun j => ⟨g⁻¹ * (f j : G) * g, by
    apply mem_jointKernel.mpr
    intro i
    have hh := mem_iInter.mp (mem_iInter.mp hYu i) j
    have hmem : (f j : G) ∈ germKernel G ((g : V) • T i) := hh
    apply (mem_germKernel_conj g _ (T i)).mp
    convert hmem using 1
    group⟩
  refine ⟨⟨conj, ?_⟩⟩
  intro j j' he
  apply hf
  apply Subtype.ext
  have he' : g⁻¹ * (f j : G) * g = g⁻¹ * (f j' : G) * g := congrArg Subtype.val he
  exact mul_left_cancel (mul_right_cancel he')

/-- Persistence includes finiteness, not just a cardinal bound in Nat.card
(which by convention is zero on infinite types). -/
theorem jointKernel_persistence {G : Subgroup V} {ι : Type*} [Finite ι]
    {T T' : ι → Cantor} (hT : T' ∈ closure (tupleOrbit G T))
    (hf : Finite (jointKernel G T)) :
    Finite (jointKernel G T') ∧ Nat.card (jointKernel G T') ≤ Nat.card (jointKernel G T) := by
  let _ := hf
  have hfin : Finite (jointKernel G T') := by
    by_contra hn
    have : Infinite (jointKernel G T') := not_finite_iff_infinite.mp hn
    let n := Nat.card (jointKernel G T) + 1
    let e : Fin n ↪ jointKernel G T' := Fin.valEmbedding.trans (Infinite.natEmbedding _)
    obtain ⟨inj⟩ := jointKernel_finiteFamily_embedding hT e e.injective
    have hl := Nat.card_le_card_of_injective inj inj.injective
    simp only [Nat.card_fin] at hl
    dsimp [n] at hl
    omega
  let _ := hfin
  obtain ⟨inj⟩ := jointKernel_finiteFamily_embedding hT id Function.injective_id
  exact ⟨hfin,Nat.card_le_card_of_injective inj inj.injective⟩

end Trichotomy
