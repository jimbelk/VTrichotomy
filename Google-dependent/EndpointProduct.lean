import EndpointCounting

namespace Trichotomy
open Set Filter
open scoped Pointwise Topology

/-- A large power followed after a fixed prefix replacement has uniformly
positive displacement and contracts a compact ambient cylinder in one basin. -/
theorem pointBasin_left_product {f h : V} {q : Cantor} (hq : q ∈ sinks f)
    {Q B : Set Cantor} (hQ : IsCompact Q) (hsub : (h • ·) '' Q ⊆ pointBasin f q)
    (hB : IsOpen B) (hqB : q ∈ B) :
    ∀ᶠ n : ℕ in atTop, MapsTo ((f^n*h) • ·) Q B ∧
      (∀ x ∈ Q, 0 < displacement (f^n*h) x) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
        cantorDist ((f^n*h) • x) ((f^n*h) • y) < cantorDist x y) := by
  obtain ⟨C,hC⟩ := exists_tableBound h
  obtain ⟨K,hK,hL⟩ := exists_biLipschitz_bound h
  have hp : 0 < K := by linarith
  have he : 0 < (1 : ℝ)/(2*K) := by positivity
  filter_upwards [pointBasin_uniform hq (hQ.image (continuous_action h)) hsub hB hqB
    ((C : ℤ)+1) he] with n hn
  refine ⟨?_,?_,?_⟩
  · intro x hx
    change (f^n*h) • x ∈ B
    rw [mul_smul]
    exact hn.1 ⟨x,hx,rfl⟩
  · intro x hx
    rw [displacement_mul]
    have hd := hn.2.1 (h • x) ⟨x,hx,rfl⟩
    have hc := (hC.displacement_bounds x).1
    omega
  · intro x hx y hy hxy
    rw [mul_smul,mul_smul]
    calc
      _ ≤ (1/(2*K)) * cantorDist (h • x) (h • y) :=
        hn.2.2 _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      _ ≤ (1/(2*K)) * (K * cantorDist x y) :=
        mul_le_mul_of_nonneg_left (hL x y).2 he.le
      _ = (1/2) * cantorDist x y := by field_simp
      _ < cantorDist x y := by linarith [cantorDist_pos_of_ne hxy]

theorem pointBasin_right_product {f h : V} {q : Cantor} (hq : q ∈ sinks f)
    {Q B : Set Cantor} (hQ : IsCompact Q) (hsub : Q ⊆ pointBasin f q)
    (hB : IsOpen B) (hqB : h • q ∈ B) :
    ∀ᶠ n : ℕ in atTop, MapsTo ((h*f^n) • ·) Q B ∧
      (∀ x ∈ Q, 0 < displacement (h*f^n) x) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
        cantorDist ((h*f^n) • x) ((h*f^n) • y) < cantorDist x y) := by
  obtain ⟨C,hC⟩ := exists_tableBound h
  obtain ⟨K,hK,hL⟩ := exists_biLipschitz_bound h
  have hp : 0 < K := by linarith
  have he : 0 < (1 : ℝ)/(2*K) := by positivity
  filter_upwards [pointBasin_uniform hq hQ hsub (hB.preimage (continuous_action h)) hqB
    ((C : ℤ)+1) he] with n hn
  refine ⟨?_,?_,?_⟩
  · intro x hx
    change (h*f^n) • x ∈ B
    rw [mul_smul]
    exact hn.1 hx
  · intro x hx
    rw [displacement_mul]
    have hd := hn.2.1 x hx
    have hc := (hC.displacement_bounds (f^n • x)).1
    omega
  · intro x hx y hy hxy
    rw [mul_smul,mul_smul]
    calc
      _ ≤ K * cantorDist (f^n • x) (f^n • y) := (hL _ _).2
      _ ≤ K * ((1/(2*K)) * cantorDist x y) :=
        mul_le_mul_of_nonneg_left (hn.2.2 _ hx _ hy) hp.le
      _ = (1/2) * cantorDist x y := by field_simp
      _ < cantorDist x y := by linarith [cantorDist_pos_of_ne hxy]

/-- Lemma 7.1, with the transition maps given by the forward and backward
limits. The compact entrance estimate and all local contractions are ambient. -/
theorem large_power_product_count {f h : V} (hf : Pure f)
    {X : Set Cantor} (hX : IsClosed X) (hNF : Disjoint X (identityLocus f))
    (hfX : MapsTo (f • ·) X X) (hhX : MapsTo (h • ·) X X)
    (_hhiX : MapsTo (h⁻¹ • ·) X X)
    (α : (X ∩ sinks f : Set Cantor) → (X ∩ sinks f : Set Cantor))
    (β : (X ∩ sources f : Set Cantor) → (X ∩ sources f : Set Cantor))
    (hdis : ∀ a ∈ X ∩ sinks f, h • a ∉ sources f)
    (hα : ∀ a, h • (a : Cantor) ∈ pointBasin f (α a))
    (hβ : ∀ b, h⁻¹ • (b : Cantor) ∈ pointBasin f⁻¹ (β b)) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ Pure ((f^n*h)^m) ∧
      Disjoint X (identityLocus ((f^n*h)^m)) ∧
      Nat.card (X ∩ sinks ((f^n*h)^m) : Set Cantor) ≤ Nat.card (Set.range α) ∧
      Nat.card (X ∩ sources ((f^n*h)^m) : Set Cantor) ≤ Nat.card (X ∩ sources f : Set Cantor) := by
  classical
  let A := X ∩ sinks f
  let R := X ∩ sources f
  let _ : Finite A := ((sinks_finite f).subset inter_subset_right).to_subtype
  let _ : Finite R := ((sources_finite f).subset inter_subset_right).to_subtype
  let p : A ⊕ R → Cantor := Sum.elim Subtype.val (fun b => h⁻¹ • (b : Cantor))
  have hp : Function.Injective p := by
    intro i j he
    cases i with
    | inl a =>
      cases j with
      | inl b => exact congrArg Sum.inl (Subtype.ext he)
      | inr b =>
        have he' : (a : Cantor) = h⁻¹ • (b : Cantor) := he
        have hhb : h • (a : Cantor) = (b : Cantor) := by rw [he',smul_inv_smul]
        exact False.elim (hdis a a.property (hhb ▸ b.property.2))
    | inr a =>
      cases j with
      | inl b =>
        have he' : h⁻¹ • (a : Cantor) = (b : Cantor) := he
        have hhb : h • (b : Cantor) = (a : Cantor) := by rw [← he',smul_inv_smul]
        exact False.elim (hdis b b.property (hhb ▸ a.property.2))
      | inr b =>
        apply congrArg Sum.inr
        apply Subtype.ext
        change h⁻¹ • (a : Cantor) = h⁻¹ • (b : Cantor) at he
        simpa only [smul_inv_smul] using congrArg (fun x : Cantor => h • x) he
  let O : A ⊕ R → Set Cantor := Sum.elim
    (fun a => (h • ·) ⁻¹' pointBasin f (α a)) (fun b => pointBasin f⁻¹ (β b))
  have hO : ∀ i, IsOpen (O i) := by
    intro i
    cases i with
    | inl a => exact (isOpen_pointBasin (α a).property.2).preimage (continuous_action h)
    | inr b => exact isOpen_pointBasin (by rw [sinks_inv]; exact (β b).property.2)
  have hpO : ∀ i, p i ∈ O i := by
    intro i
    cases i with
    | inl a => exact hα a
    | inr b => exact hβ b
  obtain ⟨u,hu,huO,hpair⟩ := finite_disjoint_cylinders p hp O hO hpO
  let U (a : A) := PiNat.wordCylinder (u (Sum.inl a))
  let W (b : R) := PiNat.wordCylinder (u (Sum.inr b))
  have hUO (a : A) : IsOpen (U a) := PiNat.isOpen_wordCylinder _
  have hWO (b : R) : IsOpen (W b) := PiNat.isOpen_wordCylinder _
  have hUC (a : A) : IsCompact (U a) := (PiNat.isClosed_wordCylinder _).isCompact
  have hWC (b : R) : IsCompact (W b) := (PiNat.isClosed_wordCylinder _).isCompact
  have hUsub (a : A) : (h • ·) '' U a ⊆ pointBasin f (α a) := by
    rintro _ ⟨x,hx,rfl⟩
    exact huO (Sum.inl a) hx
  have hWsub (b : R) : W b ⊆ pointBasin f⁻¹ (β b) := huO (Sum.inr b)
  have hUevent : ∀ᶠ n : ℕ in atTop, ∀ a : A,
      MapsTo ((f^n*h) • ·) (U a) (U (α a)) ∧
      (∀ x ∈ U a, 0 < displacement (f^n*h) x) ∧
      (∀ x ∈ U a, ∀ y ∈ U a, x ≠ y →
         cantorDist ((f^n*h) • x) ((f^n*h) • y) < cantorDist x y) := by
    apply eventually_all.mpr
    intro a
    exact pointBasin_left_product (α a).property.2 (hUC a) (hUsub a) (hUO _) (hu (Sum.inl (α a)))
  have hWevent : ∀ᶠ n : ℕ in atTop, ∀ b : R,
      MapsTo ((h⁻¹*f⁻¹^n) • ·) (W b) (W (β b)) ∧
      (∀ x ∈ W b, 0 < displacement (h⁻¹*f⁻¹^n) x) ∧
      (∀ x ∈ W b, ∀ y ∈ W b, x ≠ y →
         cantorDist ((h⁻¹*f⁻¹^n) • x) ((h⁻¹*f⁻¹^n) • y) < cantorDist x y) := by
    apply eventually_all.mpr
    intro b
    exact pointBasin_right_product (by rw [sinks_inv]; exact (β b).property.2)
      (hWC b) (hWsub b) (hWO _) (hu (Sum.inr (β b)))
  let Q := (h • ·) '' (X \ ⋃ b, W b)
  have hQC : IsCompact Q := (hX.sdiff (isOpen_iUnion hWO)).isCompact.image (continuous_action h)
  have hQX : Q ⊆ X := by
    rintro _ ⟨x,hx,rfl⟩
    exact hhX hx.1
  have hQno : Disjoint Q (sources f) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hxs
    let b : R := ⟨h • x,hhX hx.1,hxs⟩
    have hh := hu (Sum.inr b)
    change h⁻¹ • (h • x) ∈ W b at hh
    rw [inv_smul_smul] at hh
    exact hx.2 (mem_iUnion.mpr ⟨b,hh⟩)
  obtain ⟨N,hN⟩ := hf.eventually_trap_positive hX hfX hQC hQX
    (fun x hx => Set.disjoint_left.mp hNF (hQX hx)) hQno (isOpen_iUnion hUO)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu (Sum.inl ⟨x,hx⟩)⟩)
  have hUW : Disjoint (⋃ a, U a) (⋃ b, W b) := by
    apply Set.disjoint_left.mpr
    intro x hxu hxw
    obtain ⟨a,ha⟩ := mem_iUnion.mp hxu
    obtain ⟨b,hb⟩ := mem_iUnion.mp hxw
    exact Set.disjoint_left.mp (hpair (show Sum.inl a ≠ Sum.inr b by simp)) ha hb
  filter_upwards [hUevent,hWevent,eventually_ge_atTop N] with n hUn hWn hn
  let k := f^n*h
  have hWn' : ∀ b : R, MapsTo (k⁻¹ • ·) (W b) (W (β b)) ∧
      (∀ x ∈ W b, 0 < displacement k⁻¹ x) ∧
      (∀ x ∈ W b, ∀ y ∈ W b, x ≠ y →
        cantorDist (k⁻¹ • x) (k⁻¹ • y) < cantorDist x y) := by
    simpa only [k,mul_inv_rev,inv_pow] using hWn
  have hentr : MapsTo (k • ·) (X \ ⋃ b, W b) (⋃ a, U a) := by
    intro x hx
    change (f^n*h) • x ∈ ⋃ a, U a
    rw [mul_smul]
    exact (hN n hn _ ⟨x,hx,rfl⟩).1
  obtain ⟨m,hm,hpure⟩ := exists_pure_power k
  obtain ⟨hclean,hcountA,hcountR⟩ := signed_periodic_count U W α β hUW
    (fun a => (hUn a).1) (fun b => (hWn' b).1) hentr
    (fun a => (hUn a).2.1) (fun b => (hWn' b).2.1)
    (fun a => (hUn a).2.2) (fun b => (hWn' b).2.2) hm
  exact ⟨m,hm,hpure,hclean,hcountA,hcountR.trans
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)⟩

end Trichotomy
