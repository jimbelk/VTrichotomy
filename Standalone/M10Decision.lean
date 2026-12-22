import M10Positive
import M9Corollaries

/-! Theorem 9.5, decision and word problem outputs. A natural number
encodes a finite trial, including the fuel for any saturation run. -/
namespace Trichotomy.Algorithm
open Set

def seek {A : Type} [Encodable A] (test : A → Bool) (h : ∃ a, test a = true) :
    {a : A // test a = true} :=
  let check := fun n => ((Encodable.decode (α := A) n).map test).getD false
  have he : ∃ n, check n = true := by
    obtain ⟨a,ha⟩ := h
    exact ⟨Encodable.encode a,by simp [check,Encodable.encodek,ha]⟩
  let n := Nat.find he
  have hn : check n = true := Nat.find_spec he
  match hd : Encodable.decode (α := A) n with
  | none => False.elim (by simp [check,hd] at hn)
  | some a => ⟨a,by simpa [check,hd] using hn⟩

abbrev Letter (n : ℕ) := Fin n × Bool

def alphabet (n : ℕ) : List (Letter n) := (List.finRange n).product [false,true]

theorem alphabet_all {n : ℕ} (a : Letter n) : a ∈ alphabet n := by
  obtain ⟨i,b⟩ := a
  cases b <;> simp [alphabet]

variable {n : ℕ}
def signed (f : Fin n → V) (x : Letter n) : V := bif x.2 then f x.1 else (f x.1)⁻¹
def tables (t : Fin n → Table) (x : Letter n) : Table := bif x.2 then t x.1 else flip (t x.1)

theorem signed_correct {f : Fin n → V} {t : Fin n → Table} (h : ∀ i, Represents (t i) (f i))
    (x : Letter n) : Represents (tables t x) (signed f x) := by
  obtain ⟨i,b⟩ := x
  cases b
  · exact (h i).flip
  · exact h i

theorem signed_eval (f : Fin n → V) (w : List (Letter n)) :
    eval (signed f) w = FreeGroup.lift f (FreeGroup.mk w) := FreeGroup.lift_mk.symm

def generated (f : Fin n → V) := Subgroup.closure (range f)

theorem literal_input {f : Fin n → V} {t : Fin n → Table} (h : ∀ i, Represents (t i) (f i)) :
    Input (generated f) (alphabet n) (tables t) (signed f) := by
  refine ⟨alphabet_all,signed_correct h,(Subgroup.fg_iff _).mpr ⟨range f,rfl,finite_range f⟩,?_,?_⟩
  · intro w
    rw [generated,← FreeGroup.range_lift_eq_closure,signed_eval]
    exact ⟨_,rfl⟩
  · intro g
    have hg : (g : V) ∈ (FreeGroup.lift f).range := by
      rw [FreeGroup.range_lift_eq_closure]
      exact g.property
    obtain ⟨a,ha⟩ := hg
    exact ⟨a.toWord,by rw [signed_eval,FreeGroup.mk_toWord,ha]⟩

abbrev Trial (n : ℕ) := Positive ⊕ Negative (Letter n)

def trial (t : Fin n → Table) : Trial n → Bool
  | .inl c => positive (alphabet n) (tables t) c
  | .inr d => negative (tables t) d

def ValidTables (t : Fin n → Table) : Prop := ∃ f : Fin n → V, ∀ i, Represents (t i) (f i)

theorem termination {t : Fin n → Table} (h : ValidTables t) : ∃ d, trial t d = true := by
  obtain ⟨f,hf⟩ := h
  have I := literal_input hf
  by_cases hv : Group.IsVirtuallyFree (generated f)
  · obtain ⟨c,hc⟩ := I.positive_complete hv
    exact ⟨.inl c,hc⟩
  · obtain ⟨d,hd⟩ := I.negative_complete hv
    exact ⟨.inr d,hd⟩

/-- Test a finite list of cheap candidates before the exhaustive search.
The proof of termination is the same for any choice of these candidates. -/
def tryFirst {A : Type} [Encodable A] (test : A → Bool) (h : ∃ a, test a = true) :
    List A → {a : A // test a = true}
  | [] => seek test h
  | a::as => if ha : test a = true then ⟨a,ha⟩ else tryFirst test h as

/-- Try single-letter certificates at the given branch sources. Small
clopen traps are an optional shortcut and do not bound the full search. -/
def quickTrials (t : Fin n → Table) : List (Trial n) :=
  let L := alphabet n
  let A := tables t
  let depth := (program L A (0,0,[])).depth
  let pairs := L.product L
  let separated := pairs.flatMap fun (i,j) =>
    (A i).flatMap fun r => (A j).map fun s =>
      Sum.inr ([i],[j],Sum.inl (r.1,s.1))
  let traps := if depth ≤ 4 then pairs.flatMap (fun (i,j) =>
    (A j).map fun r => Sum.inr ([i],[j],Sum.inr ([r.1],depth))) else []
  let cyclic := if n = 1 ∧ depth ≤ 2 then [.inl ((0,0,[]),4,[])] else []
  separated ++ traps ++ [.inl ((0,0,[]),2,[])] ++ cyclic

def certificate (t : Fin n → Table) (h : ValidTables t) : Trial n :=
  (tryFirst (trial t) (termination h) (quickTrials t)).val

theorem certificate_passes {t : Fin n → Table} (h : ValidTables t) :
    trial t (certificate t h) = true :=
  (tryFirst (trial t) (termination h) (quickTrials t)).property

def decideVF (t : Fin n → Table) (h : ValidTables t) : Bool :=
  (certificate t h).isLeft

theorem decideVF_correct {t : Fin n → Table} {f : Fin n → V}
    (h : ∀ i, Represents (t i) (f i)) :
    decideVF t ⟨f,h⟩ = true ↔ Group.IsVirtuallyFree (generated f) := by
  have hc := certificate_passes (t := t) ⟨f,h⟩
  unfold decideVF
  cases he : certificate t ⟨f,h⟩ with
  | inl c =>
    rw [he] at hc
    exact ⟨fun _ => (literal_input h).positive_sound (c := c) hc,fun _ => rfl⟩
  | inr d =>
    rw [he] at hc
    exact ⟨fun hh => (by cases hh),fun hv => False.elim ((literal_input h).negative_sound (d := d) hc hv)⟩

theorem decideHyperbolic_correct {t : Fin n → Table} {f : Fin n → V}
    (h : ∀ i, Represents (t i) (f i)) :
    decideVF t ⟨f,h⟩ = true ↔ TauCeti.IsWordHyperbolicGroup (generated f) :=
  (decideVF_correct h).trans (virtuallyFree_iff_wordHyperbolic (literal_input h).fg)

theorem positive_outputs {t : Fin n → Table} {f : Fin n → V}
    (h : ∀ i, Represents (t i) (f i)) {c : Positive} (hc : certificate t ⟨f,h⟩ = .inl c) :
    EventuallyPeriodic (ray c.1) ∧ Finite (germKernel (generated f) (ray c.1)) ∧
    (∀ g : generated f, g ∈ germKernel (generated f) (ray c.1) ↔
      ∃ w ∈ kernelList (alphabet n) (tables t) c, eval (signed f) w = (g : V)) ∧
    ∀ w, (wordGrammar (alphabet n) (tables t) c).Derives (identityStart _) w ↔
      eval (signed f) w = 1 := by
  have hi := certificate_passes (t := t) ⟨f,h⟩
  rw [hc] at hi
  have hp : positive (alphabet n) (tables t) c = true := hi
  have I := literal_input h
  exact ⟨ray_periodic _,I.kernel_finite hp,I.kernel_list hp,I.identity_fibre hp⟩

end Trichotomy.Algorithm
