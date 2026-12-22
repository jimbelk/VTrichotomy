import M10Grammar
import AlgebraicObstructions

/-! Lemma 9.3. A saturation certificate lists the nonterminals whose
values are tracked. A discarded child is allowed only when its sibling
has certified empty language. This avoids a separate pruning algorithm. -/
namespace Trichotomy.Algorithm.Grammar
open Set
variable {N T J : Type} [DecidableEq N] (g : Grammar N T)
variable (eqv : List T → List T → Bool)

def ClosedWith (s : N) (E : N → List (List T)) (R : List N) : Prop :=
  s ∈ R ∧
  (∀ r ∈ g.copies, r.1 ∈ R → r.2 ∈ R) ∧
  (∀ r ∈ g.forks, r.1 ∈ R →
    (r.2.1 ∈ R ∧ r.2.2 ∈ R) ∨
    (r.2.1 ∈ R ∧ ∀ u ∈ E r.2.1, False) ∨
    (r.2.2 ∈ R ∧ ∀ v ∈ E r.2.2, False)) ∧
  (∀ a ∈ R, ∀ w ∈ g.sweep E a, ∃ v ∈ E a, eqv w v = true)

instance closedWithDec (s : N) (E : N → List (List T)) (R : List N) :
    Decidable (g.ClosedWith eqv s E R) := by
  unfold ClosedWith
  infer_instance

variable [DecidableEq T]
def ClosedAt (s : N) (n : ℕ) (R : List N) : Prop :=
  g.ClosedWith eqv s (g.stage n) R

instance closedDec (s : N) (n : ℕ) (R : List N) : Decidable (g.ClosedAt eqv s n R) :=
  let z := g.stageData n
  g.closedWithDec eqv s (readMemo z.1 z.2) R

def saturated (s : N) (n : ℕ) : Bool :=
  (g.symbols s).sublists.any fun R => decide (g.ClosedAt eqv s n R)

theorem saturated_iff {s : N} {n : ℕ} : g.saturated eqv s n = true ↔
    ∃ R ∈ (g.symbols s).sublists, g.ClosedAt eqv s n R := by
  simp [saturated]

variable [Group J] (ev : List T → J) (mul : ∀ u v, ev (u ++ v) = ev u * ev v)
  (eqspec : ∀ u v, eqv u v = true ↔ ev u = ev v)

def values (a : N) : Set J := {z | ∃ w, g.Derives a w ∧ ev w = z}

include mul eqspec in
theorem covers {s : N} {n : ℕ} {R : List N} (hc : g.ClosedAt eqv s n R)
    {a : N} {w : List T} (hw : g.Derives a w) (ha : a ∈ R) :
    ∃ v ∈ g.stage n a, ev w = ev v := by
  have step {a : N} (ha : a ∈ R) {v : List T} (hv : v ∈ g.sweep (g.stage n) a) :
      ∃ u ∈ g.stage n a, ev v = ev u := by
    obtain ⟨u,hu,he⟩ := hc.2.2.2 a ha v hv
    exact ⟨u,hu,(eqspec _ _).mp he⟩
  induction hw with
  | leaf hr => exact step ha ((g.mem_sweep _ _ _).mpr (.inl hr))
  | copy hr _ ih =>
    obtain ⟨u,hu,he⟩ := ih (hc.2.1 _ hr ha)
    rw [he]
    exact step ha ((g.mem_sweep _ _ _).mpr (.inr (.inl ⟨_,hr,hu⟩)))
  | fork hr _ _ ih ik =>
    rcases hc.2.2.1 _ hr ha with ⟨hb,hc⟩ | ⟨hb,hb'⟩ | ⟨hc,hc'⟩
    · obtain ⟨u,hu,he⟩ := ih hb
      obtain ⟨v,hv,hf⟩ := ik hc
      rw [mul,he,hf,← mul]
      exact step ha ((g.mem_sweep _ _ _).mpr (.inr (.inr ⟨_,_,hr,_,hu,_,hv,rfl⟩)))
    · obtain ⟨_,hu,_⟩ := ih hb
      exact False.elim (hb' _ hu)
    · obtain ⟨_,hv,_⟩ := ik hc
      exact False.elim (hc' _ hv)

include mul eqspec in
theorem lists_values {s : N} {n : ℕ} (h : g.saturated eqv s n = true) :
    g.values ev s = {z | z ∈ (g.stage n s).map ev} := by
  obtain ⟨R,_,hc⟩ := (g.saturated_iff eqv).mp h
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨v,hv,he⟩ := g.covers eqv ev mul eqspec hc hw hc.1
    exact List.mem_map.mpr ⟨v,hv,he.symm⟩
  · intro hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact ⟨v,g.stage_sound hv,rfl⟩

omit [Group J] in
private theorem finite_cutoff {a : N} (ha : (g.values ev a).Finite) :
    ∃ k, ∀ n ≥ k, ∀ z ∈ g.values ev a, ∃ v ∈ g.stage n a, z = ev v := by
  classical
  have hex (z : g.values ev a) : ∃ k, ∃ v ∈ g.stage k a, z.val = ev v := by
    obtain ⟨w,hw,he⟩ := z.property
    obtain ⟨k,hk⟩ := g.stage_complete hw
    exact ⟨k,w,hk,he.symm⟩
  choose k hk using hex
  let _ := ha.to_subtype
  obtain ⟨m,hm⟩ := (finite_range k).exists_le
  refine ⟨m,fun n hn z hz => ?_⟩
  obtain ⟨w,hw,he⟩ := hk ⟨z,hz⟩
  exact ⟨w,g.stage_mono ((hm _ (mem_range_self _)).trans hn) hw,he⟩

omit [DecidableEq N] [DecidableEq T] in
include mul in
private theorem fork_finite {a b c : N} (r : (a,b,c) ∈ g.forks)
    (ha : (g.values ev a).Finite) (hb : (g.values ev b).Nonempty)
    (hc : (g.values ev c).Nonempty) : (g.values ev b).Finite ∧ (g.values ev c).Finite := by
  obtain ⟨_,u,hu,rfl⟩ := hb
  obtain ⟨_,v,hv,rfl⟩ := hc
  constructor
  · apply (ha.image (fun z => z * (ev v)⁻¹)).subset
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨_,⟨w ++ v,.fork r hw hv,rfl⟩,by simp [mul]⟩
  · apply (ha.image (fun z => (ev u)⁻¹ * z)).subset
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨_,⟨u ++ w,.fork r hu hw,rfl⟩,by simp [mul]⟩

include mul eqspec in
theorem eventually_saturated {s : N} (hs : (g.values ev s).Finite) :
    ∃ k, ∀ n ≥ k, g.saturated eqv s n = true := by
  classical
  let R := (g.symbols s).filter fun a => decide (g.values ev a).Finite
  have mem (a : N) : a ∈ R ↔ a ∈ g.symbols s ∧ (g.values ev a).Finite := by
    simp [R]
  have cut (a : {a // a ∈ R}) := g.finite_cutoff ev ((mem _).mp a.property).2
  choose k hk using cut
  let _ := R.finite_toSet.to_subtype
  obtain ⟨m,hm⟩ := (finite_range k).exists_le
  refine ⟨m,fun n hn => (g.saturated_iff eqv).mpr ⟨R,List.mem_sublists.mpr List.filter_sublist,
    (mem s).mpr ⟨List.mem_cons_self,hs⟩,?_,?_,?_⟩⟩
  · rintro ⟨a,b⟩ hr ha
    refine (mem b).mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,hr,by simp⟩))),(((mem a).mp ha).2).subset ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨w,.copy hr hw,rfl⟩
  · rintro ⟨a,b,c⟩ hr ha
    have hb : b ∈ g.symbols s := List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,hr,by simp⟩))
    have hc : c ∈ g.symbols s := List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,hr,by simp⟩))
    rcases (g.values ev b).eq_empty_or_nonempty with h | h
    · exact .inr (.inl ⟨(mem b).mpr ⟨hb,h.symm ▸ finite_empty⟩, fun w hw =>
        (Set.notMem_empty (ev w)) (h ▸ (show ev w ∈ g.values ev b from ⟨w,g.stage_sound hw,rfl⟩))⟩)
    rcases (g.values ev c).eq_empty_or_nonempty with l | l
    · exact .inr (.inr ⟨(mem c).mpr ⟨hc,l.symm ▸ finite_empty⟩, fun w hw =>
        (Set.notMem_empty (ev w)) (l ▸ (show ev w ∈ g.values ev c from ⟨w,g.stage_sound hw,rfl⟩))⟩)
    obtain ⟨fb,fc⟩ := g.fork_finite ev mul hr ((mem a).mp ha).2 h l
    exact .inl ⟨(mem b).mpr ⟨hb,fb⟩,(mem c).mpr ⟨hc,fc⟩⟩
  · intro a ha w hw
    have hd : g.Derives a w := g.stage_sound (n := n+1) (g.mem_stage_succ.mpr (List.mem_append_right _ hw))
    obtain ⟨v,hv,he⟩ := hk ⟨a,ha⟩ n ((hm _ (mem_range_self _)).trans hn) (ev w) ⟨w,hd,rfl⟩
    exact ⟨v,hv,(eqspec _ _).mpr he⟩

include mul eqspec in
theorem halts_iff (s : N) :
    (∃ n, g.saturated eqv s n = true) ↔ (g.values ev s).Finite := by
  constructor
  · rintro ⟨n,h⟩
    rw [g.lists_values eqv ev mul eqspec h]
    exact List.finite_toSet _
  · intro h
    obtain ⟨k,hk⟩ := g.eventually_saturated eqv ev mul eqspec h
    exact ⟨k,hk k le_rfl⟩

end Trichotomy.Algorithm.Grammar
