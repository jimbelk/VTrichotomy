import QuasiTreeConverse

namespace TrichotomyAudit

abbrev X := ℕ → Bool

def attach (u : List Bool) (x : X) (j : ℕ) : Bool :=
  if h : j < u.length then u[j] else x (j - u.length)

theorem attach_spec (u : List Bool) : attach u = PiNat.prependWord u := by
  funext x j
  unfold attach
  split
  next h => exact (PiNat.prependWord_apply_of_lt h).symm
  next h => exact (PiNat.prependWord_apply_of_le (Nat.le_of_not_gt h)).symm

def partition {n : ℕ} (a : Fin n → List Bool) : Prop :=
  (⋃ i, Set.range (attach (a i))) = Set.univ ∧
  Pairwise (fun i j => Disjoint (Set.range (attach (a i))) (Set.range (attach (a j))))

def byPrefixes (f : X → X) : Prop :=
  ∃ (n : ℕ) (u v : Fin n → List Bool),
    partition u ∧ partition v ∧
      ∀ i x, f (attach (u i) x) = attach (v i) x

theorem exactV (f : X ≃ₜ X) : byPrefixes f ↔ f ∈ thompsonVSubgroup := by
  simp only [byPrefixes,partition,attach_spec,PiNat.range_prependWord,
    mem_thompsonVSubgroup_iff_exists_cone_partition,and_assoc]

theorem composition (a b : Trichotomy.V) (x : X) :
    (a * b) • x = a.val (b.val x) := rfl

theorem fgExact (G : Subgroup Trichotomy.V) :
    G.FG ↔ ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ :=
  Group.isMulFG_iff

abbrev Config (p : ℕ) := {f : ℤ → ZMod p // {i : ℤ | f i ≠ 0}.Finite}

def unpack (p : ℕ) : Trichotomy.Lamplighter p ≃ (Config p × ℤ) where
  toFun w := (⟨fun i => (w.left.val (Multiplicative.ofAdd i)).toAdd, w.left.property⟩,
    w.right.toAdd)
  invFun v := ⟨⟨fun j => Multiplicative.ofAdd (v.1.val j.toAdd), v.1.property⟩,
    Multiplicative.ofAdd v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem shiftLaw (p : ℕ) (a b : Trichotomy.Lamplighter p) :
    (unpack p (a*b)).2 = (unpack p a).2 + (unpack p b).2 ∧
    ∀ j : ℤ, (unpack p (a*b)).1.val j =
      (unpack p a).1.val j + (unpack p b).1.val (j - (unpack p a).2) := by
  refine ⟨rfl, fun j => ?_⟩
  rw [sub_eq_neg_add]
  exact congrArg Multiplicative.toAdd (RestrictedWreathProduct.mul_left_apply a b
    (Multiplicative.ofAdd j))

theorem primeLamp {p : ℕ} (hp : Nat.Prime p) :
    2 ≤ p ∧ Nat.card (ZMod p) = p ∧ IsAddCyclic (ZMod p) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨hp.two_le, by rw [Nat.card_eq_fintype_card, ZMod.card], inferInstance⟩

variable {G : Type*} [Group G]

noncomputable def imageIso {A : Type*} [Group A] (f : A →* G)
    (hf : Function.Injective f) : A ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

theorem actualSubgroup {A : Type*} [Group A] :
    Trichotomy.EmbedsIn A G ↔ ∃ H : Subgroup G, Nonempty (H ≃* A) := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f.range,⟨(imageIso f hf).symm⟩⟩
  · rintro ⟨H,⟨e⟩⟩
    exact ⟨H.subtype.comp e.symm.toMonoidHom,H.subtype_injective.comp e.symm.injective⟩

theorem vfExact [Group.FG G] :
    Group.IsVirtuallyFree G ↔
      ∃ (H : Subgroup G) (r : ℕ), Finite (G ⧸ H) ∧ Nonempty (FreeGroup (Fin r) ≃* H) := by
  simp only [Group.isVirtuallyFree_iff_exists_mulEquiv_freeGroupFin G,
    Subgroup.finiteIndex_iff_finite_quotient]

theorem ordinaryTrichotomy
    (gen : ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤)
    (ρ : G →* (X ≃ₜ X)) (faithful : Function.Injective ρ)
    (tables : ∀ g, byPrefixes (ρ g)) :
    (∃ (H : Subgroup G) (r : ℕ), Finite (G ⧸ H) ∧ Nonempty (FreeGroup (Fin r) ≃* H)) ∨
    (∃ (H : Subgroup G) (e : H ≃ (ℤ × ℤ)), ∀ a b, e (a*b) = e a + e b) ∨
    (∃ (p : ℕ), Nat.Prime p ∧ 2 ≤ p ∧ Nat.card (ZMod p) = p ∧ IsAddCyclic (ZMod p) ∧
      ∃ (H : Subgroup G) (e : H ≃ (Config p × ℤ)), ∀ a b,
        (e (a*b)).2 = (e a).2 + (e b).2 ∧
        ∀ j : ℤ, (e (a*b)).1.val j = (e a).1.val j + (e b).1.val (j - (e a).2)) := by
  let _ : Group.FG G := Group.isMulFG_iff.mpr gen
  let f := ρ.codRestrict thompsonVSubgroup (fun g => (exactV _).mp (tables g))
  have hf : Function.Injective f := fun _ _ h => faithful (congrArg Subtype.val h)
  let t := (imageIso f hf).symm
  have fg : f.range.FG := Group.fg_of_surjective f.rangeRestrict_surjective
  rcases Trichotomy.subgroup_trichotomy fg with free | plane | lamp
  · exact Or.inl (vfExact.mp (free.of_mulEquiv t))
  · obtain ⟨k,hk⟩ := plane
    let m := t.toMonoidHom.comp k
    let i := (imageIso m (t.injective.comp hk)).symm
    refine Or.inr (Or.inl ⟨m.range,i.toEquiv.trans Multiplicative.toAdd,?_⟩)
    intro a b
    exact congrArg Multiplicative.toAdd (map_mul i a b)
  · obtain ⟨p,hp,k,hk⟩ := lamp
    obtain ⟨h2,hcard,hcyc⟩ := primeLamp hp
    let m := t.toMonoidHom.comp k
    let i := (imageIso m (t.injective.comp hk)).symm
    refine Or.inr (Or.inr ⟨p,hp,h2,hcard,hcyc,m.range,i.toEquiv.trans (unpack p),?_⟩)
    intro a b
    have h := shiftLaw p (i a) (i b)
    rw [← map_mul] at h
    exact h

theorem continuousTable {f : X → X} (h : byPrefixes f) : Continuous f := by
  simp only [byPrefixes,partition,attach_spec,PiNat.range_prependWord] at h
  obtain ⟨n,u,v,⟨cov,_⟩,_,rule⟩ := h
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp
    (show x ∈ ⋃ i, PiNat.wordCylinder (u i) from cov.symm ▸ Set.mem_univ _)
  have hc : Continuous (PiNat.prependWord (v i) ∘ (PiNat.shift^[ (u i).length ])) :=
    (PiNat.continuous_prependWord _).comp (PiNat.continuous_shift.iterate _)
  apply hc.continuousAt.congr
  apply Filter.eventually_of_mem ((PiNat.isOpen_wordCylinder (u i)).mem_nhds hi)
  rintro _ ⟨w,rfl⟩
  rw [Function.comp_apply,PiNat.shift_iterate_prependWord,rule]

theorem outsideT :
    ∃ a : Trichotomy.V, byPrefixes a.val ∧ a ∉ ThompsonGroupV.thompsonT ∧
        a ∉ ThompsonGroupV.thompsonF := by
  have ht := ThompsonGroupV.swapZeroZeroOneZero_notMem_thompsonT
  exact ⟨ThompsonGroupV.swapZeroZeroOneZero,(exactV _).mpr
    ThompsonGroupV.swapZeroZeroOneZero.property,ht,
    fun h => ht (ThompsonGroupV.thompsonF_le_thompsonT h)⟩

def realize (ρ : G →* Equiv.Perm X) (tables : ∀ g, byPrefixes (ρ g)) :
    G →* (X ≃ₜ X) where
  toFun g := ⟨ρ g, continuousTable (tables g), by
    have hc := continuousTable (tables g⁻¹)
    rw [map_inv] at hc
    exact hc⟩
  map_one' := Homeomorph.ext (fun x => by
    change ρ 1 x = x
    rw [map_one]
    rfl)
  map_mul' a b := Homeomorph.ext (fun x => by
    change ρ (a*b) x = ρ a (ρ b x)
    rw [map_mul,Equiv.Perm.mul_apply])

theorem rawTrichotomy
    (gen : ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤)
    (ρ : G →* Equiv.Perm X) (faithful : Function.Injective ρ)
    (tables : ∀ g, byPrefixes (ρ g)) :
    (∃ (H : Subgroup G) (r : ℕ), Finite (G ⧸ H) ∧ Nonempty (FreeGroup (Fin r) ≃* H)) ∨
    (∃ (H : Subgroup G) (e : H ≃ (ℤ × ℤ)), ∀ a b, e (a*b) = e a + e b) ∨
    (∃ (p : ℕ), Nat.Prime p ∧ 2 ≤ p ∧ Nat.card (ZMod p) = p ∧ IsAddCyclic (ZMod p) ∧
      ∃ (H : Subgroup G) (e : H ≃ (Config p × ℤ)), ∀ a b,
        (e (a*b)).2 = (e a).2 + (e b).2 ∧
        ∀ j : ℤ, (e (a*b)).1.val j = (e a).1.val j + (e b).1.val (j - (e a).2)) := by
  apply ordinaryTrichotomy gen (realize ρ tables) _ tables
  intro a b h
  exact faithful (congrArg Homeomorph.toEquiv h)

def forget : Trichotomy.V →* Equiv.Perm X where
  toFun a := a.val.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

theorem actionExact :
    Trichotomy.EmbedsIn G Trichotomy.V ↔
      ∃ ρ : G →* Equiv.Perm X, Function.Injective ρ ∧ ∀ g, byPrefixes (ρ g) := by
  constructor
  · rintro ⟨f,hf⟩
    have hi : Function.Injective forget := by
      intro a b h
      exact Subtype.ext (Homeomorph.ext (fun x => DFunLike.congr_fun h x))
    exact ⟨forget.comp f,hi.comp hf,fun g => (exactV _).mpr (f g).property⟩
  · rintro ⟨ρ,hi,ht⟩
    let r := realize ρ ht
    refine ⟨r.codRestrict thompsonVSubgroup (fun g => (exactV _).mp (ht g)),?_⟩
    intro a b h
    exact hi (congrArg (fun v : Trichotomy.V => v.val.toEquiv) h)

theorem noExtraRestriction (K : Subgroup Trichotomy.V) :
    K.FG ↔ (∃ S : Finset K, Subgroup.closure (S : Set K) = ⊤) ∧
      ∃ ρ : K →* Equiv.Perm X, Function.Injective ρ ∧ ∀ k, byPrefixes (ρ k) :=
  ⟨fun h => ⟨(fgExact K).mp h,actionExact.mp ⟨K.subtype,K.subtype_injective⟩⟩,
    fun h => (fgExact K).mpr h.1⟩

end TrichotomyAudit
