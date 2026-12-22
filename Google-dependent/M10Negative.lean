import M10Clopen

namespace Trichotomy.Algorithm
open Set

def grows (A : Table) (p : Word) : Prop :=
  ∃ r ∈ A, r.1 <+: p ∧ p <+: target r p ∧ p ≠ target r p
def still (A : Table) (p : Word) : Prop :=
  ∃ r ∈ A, r.1 <+: p ∧ p = target r p

def sepTest (A B : Table) (p q : Word) : Prop :=
  same (compose A B) (compose B A) = true ∧ grows A p ∧ still B p ∧ grows B q

instance (A B : Table) (p q : Word) : Decidable (sepTest A B p q) := by
  unfold sepTest grows still
  infer_instance

variable {A B : Table} {a b : V} {p q : Word}

theorem grows_sink (ha : Represents A a) (hp : grows A p) :
    ∃ x ∈ PiNat.wordCylinder p, x ∈ sinks a := by
  obtain ⟨r,hr,hpre,⟨v,hv⟩,hne⟩ := hp
  have h := refinement ha hr hpre
  rw [← hv] at h
  exact h.exists_fixed_extension (fun he => hne (by simp [← hv,he]))

theorem sep_sound {G : Subgroup V} {a b : G} (ha : Represents A a) (hb : Represents B b)
    (h : sepTest A B p q) : EmbedsIn Z2 G := by
  obtain ⟨hc,hp,⟨r,hr,hu,hv⟩,hq⟩ := h
  obtain ⟨x,hx,hxa⟩ := grows_sink ha hp
  obtain ⟨y,_,hyb⟩ := grows_sink hb hq
  have hxb := (identity_row (refinement hb hr hu) hx).mpr hv
  obtain ⟨hfix,hzero⟩ := (mem_identityLocus_iff_fixed_and_zero _ _).mp hxb
  have hab := ((ha.compose hb).same_iff (hb.compose ha)).mp hc
  apply embedsZ2_of_commuting_relation (a := a) (b := b) (Subtype.ext hab)
  intro m n he
  have hh : (a : V)^m * (b : V)^n = 1 := congrArg Subtype.val he
  have h₁ := congrArg (fun g : V => displacement g x) hh
  simp only [displacement_mul,zpow_smul_of_fixed hfix,displacement_zpow_of_fixed hxa.1,
    displacement_zpow_of_fixed hfix,hzero,mul_zero,add_zero,displacement_one] at h₁
  have hm := (mul_eq_zero.mp h₁).resolve_right (ne_of_gt hxa.2)
  rw [hm,zpow_zero,one_mul] at hh
  have h₂ := displacement_zpow_of_fixed hyb.1 n
  rw [hh,displacement_one] at h₂
  exact ⟨hm,(mul_eq_zero.mp h₂.symm).resolve_right (ne_of_gt hyb.2)⟩

theorem grows_deep (ha : Represents A a) {x : Cantor} (hx : x ∈ sinks a) (k : ℕ) :
    ∃ p, k ≤ p.length ∧ x ∈ PiNat.wordCylinder p ∧ grows A p := by
  obtain ⟨u,v,hr,hu⟩ := ha.total x
  obtain ⟨p,q,hp,hx',hne,he⟩ := sink_trapping hx (max k u.length)
  have hpre := comparable_prefix hu hx' (by omega)
  have ht := (refinement ha hr hpre).target_eq he
  refine ⟨p,by omega,hx',_,hr,hpre,?_,?_⟩
  · rw [ht]; exact List.prefix_append _ _
  · rw [ht]
    exact ne_of_apply_ne List.length (ne_of_lt (length_lt_append_of_ne_nil p hne))

theorem sep_complete {x y : Cantor} (ha : Represents A a) (hb : Represents B b)
    (hc : Commute a b) (hx : x ∈ sinks a) (hi : x ∈ identityLocus b) (hy : y ∈ sinks b) :
    ∃ p q, sepTest A B p q := by
  obtain ⟨u,v,hr,hu⟩ := hb.total x
  obtain ⟨p,hp,hx',hg⟩ := grows_deep ha hx u.length
  obtain ⟨q,_,_,hq⟩ := grows_deep hb hy 0
  have hpre := comparable_prefix hu hx' hp
  exact ⟨p,q,((ha.compose hb).same_iff (hb.compose ha)).mpr hc.eq,hg,
    ⟨_,hr,hpre,(identity_row (refinement hb hr hpre) hx').mp hi⟩,hq⟩

variable {T : Type} {G : Subgroup V} {tab : T → Table} {σ : T → V}

structure Input (G : Subgroup V) (letters : List T) (tab : T → Table) (σ : T → V) : Prop where
  alphabet : ∀ t, t ∈ letters
  table : ∀ t, Represents (tab t) (σ t)
  fg : G.FG
  member : ∀ w, eval σ w ∈ G
  onto : ∀ g : G, ∃ w, eval σ w = (g : V)

abbrev Negative (T : Type) := List T × List T × ((Word × Word) ⊕ (List Word × ℕ))

def negative (tab : T → Table) (d : Negative T) : Bool :=
  let A := wordTable tab d.1
  let B := wordTable tab d.2.1
  match d.2.2 with
  | .inl (p,q) => decide (sepTest A B p q)
  | .inr (W,k) => decide (trapTest A B W k)

variable {letters : List T}
theorem Input.negative_sound (I : Input G letters tab σ) {d : Negative T}
    (hd : negative tab d = true) : ¬ Group.IsVirtuallyFree G := by
  obtain ⟨u,v,⟨p,q⟩ | ⟨W,k⟩⟩ := d
  · intro hv
    exact virtuallyFree_noZ2 hv (sep_sound (a := ⟨_,I.member u⟩) (b := ⟨_,I.member v⟩)
      (p := p) (q := q) (wordTable_correct I.table u) (wordTable_correct I.table v)
      (of_decide_eq_true hd))
  · have hh := trap_sound (W := W) (k := k) (wordTable_correct I.table u)
      (wordTable_correct I.table v) (of_decide_eq_true hd)
    exact TrapWitness.not_virtuallyFree (s := (⟨_,I.member u⟩ : G)) (t := ⟨_,I.member v⟩) hh

theorem Input.negative_complete (I : Input G letters tab σ) (hv : ¬ Group.IsVirtuallyFree G) :
    ∃ d, negative tab d = true := by
  have htab (a : G) : ∃ w, Represents (wordTable tab w) (a : V) := by
    obtain ⟨w,hw⟩ := I.onto a
    exact ⟨w,hw ▸ wordTable_correct I.table w⟩
  by_cases hz : NoZ2 G
  · obtain ⟨a,b,U,h,_⟩ := prime_derived_trap I.fg hz hv
    obtain ⟨W,rfl⟩ := region_complete h.2.1
    obtain ⟨u,hu⟩ := htab a
    obtain ⟨v,hv⟩ := htab b
    obtain ⟨k,hk⟩ := trap_complete hu hv h
    exact ⟨(u,v,.inr (W,k)),decide_eq_true hk⟩
  · obtain ⟨a,b,x,y,h,hx,hi,hy⟩ := exists_triangular_witness (not_not.mp hz)
    obtain ⟨u,hu⟩ := htab a
    obtain ⟨v,hv⟩ := htab b
    obtain ⟨p,q,hpq⟩ := sep_complete hu hv h.1 hx hi hy
    exact ⟨(u,v,.inl (p,q)),decide_eq_true hpq⟩

end Trichotomy.Algorithm
