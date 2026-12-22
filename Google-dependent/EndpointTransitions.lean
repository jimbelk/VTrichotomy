import EndpointProduct

namespace Trichotomy
open Set Filter
open scoped Pointwise Topology

/-- Literal form of Lemma 7.1: construct both transition maps as limits and
obtain the stated bounds for all sufficiently large n. No finite generation
or minimum endpoint-count hypothesis is used here. -/
theorem exists_transitions_large_power_product {f h : V} (hf : Pure f)
    {X : Set Cantor} (hX : IsClosed X) (hNF : Disjoint X (identityLocus f))
    (hfX : MapsTo (f • ·) X X) (hfiX : MapsTo (f⁻¹ • ·) X X)
    (hhX : MapsTo (h • ·) X X) (hhiX : MapsTo (h⁻¹ • ·) X X)
    (hdis : Disjoint ((h • ·) '' (X ∩ sinks f)) (X ∩ sources f)) :
    ∃ (α : (X ∩ sinks f : Set Cantor) → (X ∩ sinks f : Set Cantor))
      (β : (X ∩ sources f : Set Cantor) → (X ∩ sources f : Set Cantor)),
      (∀ a : (X ∩ sinks f : Set Cantor), Tendsto (fun n : ℕ => f^n • (h • (a : Cantor))) atTop (𝓝 (α a : Cantor))) ∧
      (∀ b : (X ∩ sources f : Set Cantor), Tendsto (fun n : ℕ => f⁻¹^n • (h⁻¹ • (b : Cantor))) atTop (𝓝 (β b : Cantor))) ∧
      ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ Pure ((f^n*h)^m) ∧
        Disjoint X (identityLocus ((f^n*h)^m)) ∧
        Nat.card (X ∩ sinks ((f^n*h)^m) : Set Cantor) ≤ Nat.card (Set.range α) ∧
        Nat.card (X ∩ sources ((f^n*h)^m) : Set Cantor) ≤ Nat.card (X ∩ sources f : Set Cantor) := by
  classical
  have hdis' : ∀ a ∈ X ∩ sinks f, h • a ∉ sources f := by
    intro a ha hr
    exact Set.disjoint_left.mp hdis ⟨a,ha,rfl⟩ ⟨hhX ha.1,hr⟩
  have hex (a : (X ∩ sinks f : Set Cantor)) : ∃ q : (X ∩ sinks f : Set Cantor),
      h • (a : Cantor) ∈ pointBasin f q := by
    have haX : h • (a : Cantor) ∈ X := hhX a.property.1
    obtain ⟨q,hq,ht⟩ := hf.forward_limit (Set.disjoint_left.mp hNF haX) (hdis' _ a.property)
    exact ⟨⟨q,hX.mem_of_tendsto ht (Eventually.of_forall fun n => mapsTo_pow hfX n haX),hq⟩,ht⟩
  have hex' (b : (X ∩ sources f : Set Cantor)) : ∃ q : (X ∩ sources f : Set Cantor),
      h⁻¹ • (b : Cantor) ∈ pointBasin f⁻¹ q := by
    have hbX : h⁻¹ • (b : Cantor) ∈ X := hhiX b.property.1
    have hbS : h⁻¹ • (b : Cantor) ∉ sinks f := by
      intro hs
      have hh := hdis' _ ⟨hbX,hs⟩
      rw [smul_inv_smul] at hh
      exact hh b.property.2
    obtain ⟨q,hq,ht⟩ := hf.backward_limit (Set.disjoint_left.mp hNF hbX) hbS
    exact ⟨⟨q,hX.mem_of_tendsto ht (Eventually.of_forall fun n => mapsTo_pow hfiX n hbX),hq⟩,ht⟩
  choose α hα using hex
  choose β hβ using hex'
  exact ⟨α,β,hα,hβ,large_power_product_count hf hX hNF hfX hhX hhiX α β hdis' hα hβ⟩

end Trichotomy
