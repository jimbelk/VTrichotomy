import AlgebraicObstructions

namespace Trichotomy
open Set
open scoped Pointwise Function
set_option linter.unusedSectionVars false

/-- An action element is supported in S if it fixes every point outside S. -/
def SupportedIn {H X : Type*} [SMul H X] (g : H) (S : Set X) : Prop :=
  ∀ x ∉ S, g • x = x

section FaithfulAction
variable {H X : Type*} [Group H] [MulAction H X] [FaithfulSMul H X]

theorem SupportedIn.conj {s : H} {S : Set X} (hs : SupportedIn s S) (t : H) :
    SupportedIn (t * s * t⁻¹) (t • S) := by
  intro x hx
  have hn : t⁻¹ • x ∉ S := by simpa [mem_smul_set_iff_inv_smul_mem] using hx
  simp only [mul_smul,hs _ hn,smul_inv_smul]

theorem SupportedIn.mul {s t : H} {S : Set X}
    (hs : SupportedIn s S) (ht : SupportedIn t S) : SupportedIn (s*t) S := by
  intro x hx
  rw [mul_smul,ht x hx,hs x hx]

theorem SupportedIn.inv {s : H} {S : Set X} (hs : SupportedIn s S) :
    SupportedIn s⁻¹ S := by
  intro x hx
  calc
    s⁻¹ • x = s⁻¹ • (s • x) := congrArg (s⁻¹ • ·) (hs x hx).symm
    _ = x := inv_smul_smul _ _

theorem SupportedIn.pow {s : H} {S : Set X} (hs : SupportedIn s S) (n : ℕ) :
    SupportedIn (s^n) S := by
  induction n with
  | zero => simp [SupportedIn]
  | succ n ih => rw [pow_succ]; exact ih.mul hs

theorem SupportedIn.zpow {s : H} {S : Set X} (hs : SupportedIn s S) (n : ℤ) :
    SupportedIn (s^n) S := by
  cases n with
  | ofNat n => simpa [zpow_natCast] using hs.pow n
  | negSucc n => simpa [zpow_negSucc] using (hs.pow (n+1)).inv

theorem eq_one_of_supported_disjoint {s : H} {S T : Set X}
    (hs : SupportedIn s S) (ht : SupportedIn s T) (hd : Disjoint S T) : s = 1 := by
  apply eq_of_smul_eq_smul (α := X)
  intro x
  rw [one_smul]
  by_cases hx : x ∈ S
  · exact ht x (Set.disjoint_left.mp hd hx)
  · exact hs x hx

theorem commute_of_supported_disjoint {s t : H} {S T : Set X}
    (hs : SupportedIn s S) (ht : SupportedIn t T) (hd : Disjoint S T) : Commute s t := by
  apply eq_of_smul_eq_smul (α := X)
  intro x
  simp only [mul_smul]
  by_cases hx : s • x = x
  · rw [hx]
    by_cases hy : t • x = x
    · rwa [hy]
    · have h1 : t • x ∈ T := by
        by_contra hn
        have he := ht _ hn
        exact hy ((MulAction.injective t) he)
      exact hs _ (Set.disjoint_right.mp hd h1)
  · have h1 : x ∈ S := by by_contra hn; exact hx (hs _ hn)
    have h2 : s • x ∈ S := by
      by_contra hn
      exact hx ((MulAction.injective s) (hs _ hn))
    rw [ht _ (Set.disjoint_left.mp hd h1), ht _ (Set.disjoint_left.mp hd h2)]

/-- A strictly forward trapping region disjoint from S gives disjoint translates. -/
theorem wandering_of_trapping (t : H) {S W : Set X} (hd : Disjoint S W)
    (hs : MapsTo (t • ·) S W) (hw : MapsTo (t • ·) W W) :
    ∀ i j : ℤ, i ≠ j → Disjoint (t^i • S) (t^j • S) := by
  have hp (n : ℕ) : MapsTo (t^(n+1) • ·) S W := by
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      intro x hx
      change t^(n+1+1) • x ∈ W
      rw [pow_succ',mul_smul]
      exact hw (ih hx)
  have hz (k : ℤ) (hk : 0 < k) : Disjoint S (t^k • S) := by
    have he : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk.le).symm
    rw [he,zpow_natCast]
    apply hd.mono_right
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show k.toNat ≠ 0 by omega)
    rw [hn]
    exact hp n hy
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this j i hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
  have hh := hz (j-i) (sub_pos.mpr hlt)
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have h1 : t^(-i) • x ∈ S := by
    simpa [zpow_neg,mem_smul_set_iff_inv_smul_mem] using hxi
  have h2 : t^(-i) • x ∈ t^(j-i) • S := by
    obtain ⟨y,hy,rfl⟩ := hxj
    refine ⟨y,hy,?_⟩
    rw [← mul_smul,← zpow_add]
    rw [show -i+j = j-i by omega]
  exact Set.disjoint_left.mp hh h1 h2

variable {A : Type*} [Group A]

/-- The i-th coordinate homomorphism, obtained by translating the lamp. -/
def lampCoordinate (lamp : A →* H) (t : H) (i : Multiplicative ℤ) : A →* H :=
  (MulAut.conj (t^i.toAdd)).toMonoidHom.comp lamp

theorem lampCoordinate_apply (lamp : A →* H) (t : H) (i : Multiplicative ℤ) (a : A) :
    lampCoordinate lamp t i a = t^i.toAdd * lamp a * (t^i.toAdd)⁻¹ := rfl

theorem lampCoordinate_injective {lamp : A →* H} (hi : Function.Injective lamp)
    (t : H) (i : Multiplicative ℤ) : Function.Injective (lampCoordinate lamp t i) :=
  (MulAut.conj _).injective.comp hi

variable (lamp : A →* H) (t : H) {S : Set X}
variable (hs : ∀ a, SupportedIn (lamp a) S)
variable (hw : ∀ i j : ℤ, i ≠ j → Disjoint (t^i • S) (t^j • S))

include hs in
theorem lampCoordinate_supported (i : Multiplicative ℤ) (a : A) :
    SupportedIn (lampCoordinate lamp t i a) (t^i.toAdd • S) :=
  (hs a).conj _

include hs hw in
theorem lampCoordinate_commute {i j : Multiplicative ℤ} (hij : i ≠ j) (a b : A) :
    Commute (lampCoordinate lamp t i a) (lampCoordinate lamp t j b) :=
  commute_of_supported_disjoint
    (lampCoordinate_supported lamp t hs i a) (lampCoordinate_supported lamp t hs j b)
    (hw _ _ hij)

/-- The universal property of the *restricted* wreath product implements the
shift and the finitely supported lamp coordinates. -/
noncomputable def wanderingHom :
    StandardRestrictedWreathProduct A (Multiplicative ℤ) →* H :=
  (RestrictedWreathProduct.homEquiv H).symm
    ⟨(lampCoordinate lamp t, zpowersHom H t),
      ⟨fun _ _ hij a b => lampCoordinate_commute lamp t hs hw hij a b, by
        intro γ i a
        simp only [zpowersHom_apply,lampCoordinate_apply,smul_eq_mul]
        change t^γ.toAdd * (t^i.toAdd * lamp a * (t^i.toAdd)⁻¹) * (t^γ.toAdd)⁻¹ =
          t^(γ.toAdd + i.toAdd) * lamp a * (t^(γ.toAdd + i.toAdd))⁻¹
        rw [zpow_add,mul_inv_rev]
        group⟩⟩

/-- The base product has no kernel: a nontrivial coordinate moves a point
which all the other coordinates fix. -/
theorem wanderingBase_eq_one {hi : Function.Injective lamp}
    (f : RestrictedBase A (Multiplicative ℤ))
    (hf : RestrictedBase.lift (lampCoordinate lamp t)
      (fun _ _ hij a b => lampCoordinate_commute lamp t hs hw hij a b) f = 1) : f = 1 := by
  classical
  apply RestrictedBase.ext
  intro i
  change (f : Multiplicative ℤ → A) i = 1
  by_contra hne
  let c := lampCoordinate lamp t
  let F := fun j => c j ((f : Multiplicative ℤ → A) j)
  have hiS : i ∈ f.support := RestrictedBase.mem_support_iff.mpr hne
  have hiF : F i ≠ 1 := by
    intro he
    exact hne (lampCoordinate_injective hi t i (he.trans (map_one (c i)).symm))
  obtain ⟨x,hx⟩ : ∃ x : X, F i • x ≠ x := by
    by_contra! h
    exact hiF (eq_of_smul_eq_smul fun x => (h x).trans (one_smul H x).symm)
  have hxS : x ∈ t^i.toAdd • S := by
    by_contra h
    exact hx (lampCoordinate_supported lamp t hs i _ x h)
  let hc : (f.support : Set (Multiplicative ℤ)).Pairwise (Commute on F) :=
    fun j _ k _ hjk => lampCoordinate_commute lamp t hs hw hjk _ _
  let hc' : ((f.support.erase i : Finset (Multiplicative ℤ)) : Set (Multiplicative ℤ)).Pairwise
      (Commute on F) := fun j hj k hk hjk => hc (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
  have hfix : (f.support.erase i).noncommProd F hc' • x = x := by
    apply Finset.noncommProd_induction _ _ _ (fun g : H => g • x = x)
    · intro a b ha hb; rw [mul_smul,hb,ha]
    · exact one_smul H x
    · intro j hj
      exact lampCoordinate_supported lamp t hs j _ x
        (Set.disjoint_left.mp (hw _ _ (Ne.symm (Finset.ne_of_mem_erase hj))) hxS)
  rw [RestrictedBase.lift_apply] at hf
  change f.support.noncommProd F hc = 1 at hf
  rw [← Finset.mul_noncommProd_erase _ hiS F hc] at hf
  have he := congrArg (fun g : H => g • x) hf
  rw [mul_smul,hfix,one_smul] at he
  exact hx he

/-- Disjoint translated supports imply the full wreath map is injective.
It is enough that the lamp group is nontrivial and abelian. -/
theorem wanderingHom_injective (hi : Function.Injective lamp)
    (hcomm : ∀ a b : A, Commute a b) {a₀ : A} (ha₀ : a₀ ≠ 1) :
    Function.Injective (wanderingHom lamp t hs hw) := by
  classical
  let c := lampCoordinate lamp t
  let B := RestrictedBase.lift c
    (fun _ _ hij a b => lampCoordinate_commute lamp t hs hw hij a b)
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro w h
  have he : B w.left * t^w.right.toAdd = 1 := h
  have hB := show Commute (B w.left) (lamp a₀) by
    rw [RestrictedBase.lift_apply]
    apply Finset.noncommProd_induction _ _ _ (fun g : H => Commute g (lamp a₀))
    · intro a b ha hb; exact ha.mul_left hb
    · exact Commute.one_left _
    · intro i _
      by_cases hii : i = 1
      · subst i
        simpa [c,lampCoordinate_apply] using (hcomm ((w.left : Multiplicative ℤ → A) 1) a₀).map lamp
      · have hh := lampCoordinate_commute lamp t hs hw hii ((w.left : Multiplicative ℤ → A) i) a₀
        simpa [c,lampCoordinate_apply] using hh
  have ht : t^w.right.toAdd = (B w.left)⁻¹ := eq_inv_of_mul_eq_one_right he
  have htw : w.right.toAdd = 0 := by
    by_contra hn
    have hc : Commute (t^w.right.toAdd) (lamp a₀) := ht.symm ▸ hB.inv_left
    have hh : t^w.right.toAdd * lamp a₀ * (t^w.right.toAdd)⁻¹ = lamp a₀ := by
      rw [hc.eq,mul_assoc,mul_inv_cancel,mul_one]
    have hsup := (hs a₀).conj (t^w.right.toAdd)
    rw [hh] at hsup
    have hd := hw 0 _ (Ne.symm hn)
    rw [zpow_zero,one_smul] at hd
    exact ha₀ (hi ((eq_one_of_supported_disjoint (hs a₀) hsup hd).trans (map_one lamp).symm))
  rw [htw,zpow_zero,mul_one] at he
  have hbase := wanderingBase_eq_one lamp t hs hw (hi := hi) w.left he
  change w = 1
  apply SemidirectProduct.ext
  · exact hbase
  · exact htw

/-- An infinite-order wandering lamp provides two independent commuting
infinite-order elements (the lamp and its first translate). -/
theorem wandering_embedsZ2 {s t : H} {S : Set X} (hs : SupportedIn s S)
    (hw : ∀ i j : ℤ, i ≠ j → Disjoint (t^i • S) (t^j • S))
    (hinf : ¬ IsOfFinOrder s) : EmbedsIn Z2 H := by
  let b := t*s*t⁻¹
  have hb : SupportedIn b (t • S) := hs.conj t
  have hd := hw 0 1 (by decide)
  rw [zpow_zero,zpow_one,one_smul] at hd
  apply embedsZ2_of_commuting_relation (commute_of_supported_disjoint hs hb hd)
  intro m n he
  have hab : s^m = b^(-n) := by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left he
  have hb' := hb.zpow (-n)
  rw [← hab] at hb'
  have hm := eq_one_of_supported_disjoint (hs.zpow m) hb' hd
  have hn : b^n = 1 := by simpa [hm] using he
  have hs' : s^n = 1 := by
    have hh : b^n = t * s^n * t⁻¹ := conj_zpow
    rw [hh] at hn
    have he := congrArg (fun g : H => t⁻¹ * g * t) hn
    simpa [mul_assoc] using he
  exact ⟨zpow_eq_one_of_infinite_iff hinf |>.mp hm,zpow_eq_one_of_infinite_iff hinf |>.mp hs'⟩

/-- A nontrivial finite-order wandering lamp has a prime-order power, giving
an embedding of the corresponding prime lamplighter. -/
theorem wandering_embedsPrimeLamplighter {s t : H} {S : Set X}
    (hs : SupportedIn s S)
    (hw : ∀ i j : ℤ, i ≠ j → Disjoint (t^i • S) (t^j • S))
    (hne : s ≠ 1) (hfin : IsOfFinOrder s) :
    ∃ p : ℕ, p.Prime ∧ EmbedsIn (Lamplighter p) H := by
  obtain ⟨p,k,hp,_,ho⟩ := exists_prime_order_pow hne hfin
  let P := Subgroup.zpowers (s^k)
  have hc : Nat.card P = p := by simpa [P,Nat.card_zpowers] using ho
  let e : Multiplicative (ZMod p) ≃* P := by
    have e := zmodCyclicMulEquiv (show IsCyclic P by infer_instance)
    rw [hc] at e
    exact e
  let lamp := P.subtype.comp e.toMonoidHom
  have hl (a : Multiplicative (ZMod p)) : SupportedIn (lamp a) S := by
    obtain ⟨n,hn⟩ := (e a).property
    change (s^k)^n = (e a : H) at hn
    rw [show lamp a = (s^k)^n from hn.symm]
    exact (hs.pow k).zpow n
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := exists_ne (1 : Multiplicative (ZMod p))
  exact ⟨p,hp,wanderingHom lamp t hl hw,
    wanderingHom_injective lamp t hl hw (Subtype.val_injective.comp e.injective)
      (fun a b => Commute.all a b) ha⟩

/-- The full isomorphism with the subgroup generated by the lamp and shift,
not merely the obstruction embeddings. -/
theorem wandering_cyclic_subgroup_iso {s t : H} {S : Set X}
    (hs : SupportedIn s S) (hne : s ≠ 1)
    (hw : ∀ i j : ℤ, i ≠ j → Disjoint (t^i • S) (t^j • S)) :
    Nonempty (StandardRestrictedWreathProduct (Subgroup.zpowers s) (Multiplicative ℤ) ≃*
      Subgroup.closure ({s,t} : Set H)) := by
  classical
  let A := Subgroup.zpowers s
  let lamp := A.subtype
  have hl (a : A) : SupportedIn (lamp a) S := by
    obtain ⟨n,hn⟩ := a.property
    change s^n = (a : H) at hn
    rw [show lamp a = s^n from hn.symm]
    exact hs.zpow n
  let f := wanderingHom lamp t hl hw
  have hcomm (a b : A) : Commute a b := by
    obtain ⟨m,hm⟩ := a.property
    obtain ⟨n,hn⟩ := b.property
    apply Subtype.ext
    change (a : H)*(b : H) = (b : H)*(a : H)
    rw [← hm,← hn]
    exact (Commute.zpow_zpow_self s m n).eq
  let a₀ : A := ⟨s,Subgroup.mem_zpowers s⟩
  have ha₀ : a₀ ≠ 1 := fun h => hne (congrArg Subtype.val h)
  have hi := wanderingHom_injective lamp t hl hw Subtype.val_injective hcomm ha₀
  let K := Subgroup.closure ({s,t} : Set H)
  have hsk : s ∈ K := Subgroup.subset_closure (by simp)
  have htk : t ∈ K := Subgroup.subset_closure (by simp)
  have hle : f.range ≤ K := by
    rintro _ ⟨w,rfl⟩
    change RestrictedBase.lift (lampCoordinate lamp t)
      (fun _ _ hij a b => lampCoordinate_commute lamp t hl hw hij a b) w.left *
        t^w.right.toAdd ∈ K
    apply K.mul_mem _ (K.zpow_mem htk _)
    rw [RestrictedBase.lift_apply]
    apply Finset.noncommProd_induction _ _ _ (fun g : H => g ∈ K)
    · exact fun a b ha hb => K.mul_mem ha hb
    · exact K.one_mem
    · intro i _
      rw [lampCoordinate_apply]
      obtain ⟨m,hm⟩ := ((w.left : Multiplicative ℤ → A) i).property
      have hmem : lamp ((w.left : Multiplicative ℤ → A) i) ∈ K := by
        change ((w.left : Multiplicative ℤ → A) i : H) ∈ K
        rw [← hm]
        exact K.zpow_mem hsk _
      exact K.mul_mem (K.mul_mem (K.zpow_mem htk _) hmem)
        (K.inv_mem (K.zpow_mem htk _))
  have hge : K ≤ f.range := by
    apply (Subgroup.closure_le f.range).2
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨RestrictedWreathProduct.single (1 : Multiplicative ℤ) a₀,?_⟩
      simp [f,wanderingHom,lampCoordinate_apply,a₀,lamp]
    · refine ⟨SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)),?_⟩
      simp [f,wanderingHom]
  let e := MulEquiv.ofBijective (f.codRestrict K fun x => hle ⟨x,rfl⟩)
    ⟨fun x y h => hi (congrArg Subtype.val h),fun y => by
      obtain ⟨x,hx⟩ := hge y.property
      exact ⟨x,Subtype.ext hx⟩⟩
  exact ⟨e⟩

/-- The wandering shift has infinite order, as its nonzero powers cannot
preserve the support of a nonidentity lamp. -/
theorem wandering_shift_infinite {s t : H} {S : Set X}
    (hs : SupportedIn s S) (hne : s ≠ 1)
    (hw : ∀ i j : ℤ, i ≠ j → Disjoint (t^i • S) (t^j • S)) :
    ¬ IsOfFinOrder t := by
  intro hf
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have hd := hw 0 (n : ℤ) (by omega)
  rw [zpow_zero,zpow_natCast,he,one_smul] at hd
  exact hne (eq_one_of_supported_disjoint hs hs hd)

end FaithfulAction
end Trichotomy
