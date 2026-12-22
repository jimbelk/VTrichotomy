import M10Negative
import M10Fibres

namespace Trichotomy.Algorithm
open Set
open Program

/-- A finite certificate includes the stage and an optional selection
of symbols. An empty list selects the entire finite grammar. -/
abbrev Bound := ℕ × List Node

def tracked {T : Type} (g : Grammar Node T) (b : Bound) :=
  if b.2.isEmpty then (g.symbols startNode).dedup else b.2

def closed {T : Type} [DecidableEq T] (g : Grammar Node T) (eqv : List T → List T → Bool) (b : Bound) :=
  decide (g.ClosedAt eqv startNode b.1 (tracked g b))

variable {T J : Type} [DecidableEq T] [Group J]

theorem closed_exists (g : Grammar Node T) (eqv : List T → List T → Bool) (ev : List T → J)
    (mul : ∀ u v, ev (u ++ v) = ev u * ev v)
    (eqspec : ∀ u v, eqv u v = true ↔ ev u = ev v) (hf : (g.values ev startNode).Finite) :
    ∃ b, closed g eqv b = true := by
  obtain ⟨n,hs⟩ := (g.halts_iff eqv ev mul eqspec startNode).mpr hf
  obtain ⟨R,_,hc⟩ := (g.saturated_iff eqv).mp hs
  have hn : R ≠ [] := by intro h; have := hc.1; simp [h] at this
  exact ⟨(n,R),by simp [closed,tracked,hn,hc]⟩

abbrev Positive := RayCode × Bound

def positive (letters : List T) (tab : T → Table) (c : Positive) :=
  closed (program letters tab c.1).grammar (tableEq tab) c.2

def kernelList (letters : List T) (tab : T → Table) (c : Positive) :=
  (program letters tab c.1).grammar.stage c.2.1 startNode

def wordGrammar (letters : List T) (tab : T → Table) (c : Positive) :=
  (program letters tab c.1).grammar.decorate (tableEq tab) c.2.1

def identityStart (T : Type) : Node × List T := (startNode,[])

variable {G : Subgroup V} {letters : List T} {tab : T → Table} {σ : T → V}

theorem Input.kernel_list (I : Input G letters tab σ) {c : Positive}
    (hc : positive letters tab c = true) (g : G) :
    g ∈ germKernel G (ray c.1) ↔ ∃ w ∈ kernelList letters tab c, eval σ w = (g : V) := by
  let L := (program letters tab c.1).grammar
  have h := of_decide_eq_true (show decide (L.ClosedAt (tableEq tab) startNode c.2.1
    (tracked L c.2)) = true from hc)
  constructor
  · intro hg
    obtain ⟨w,hw⟩ := I.onto g
    have hd : L.Derives startNode w := (germ_grammar I.alphabet I.table c.1 w).mpr
      (by rw [hw]; exact hg)
    obtain ⟨v,hv,he⟩ := L.covers _ (eval σ) (eval_append σ) (tableEq_correct I.table) h hd h.1
    exact ⟨v,hv,he.symm.trans hw⟩
  · rintro ⟨w,hw,he⟩
    rw [mem_germKernel,← he]
    exact (germ_grammar I.alphabet I.table c.1 w).mp (L.stage_sound hw)

theorem Input.kernel_finite (I : Input G letters tab σ) {c : Positive}
    (hc : positive letters tab c = true) : Finite (germKernel G (ray c.1)) := by
  let S := (kernelList letters tab c).map (eval σ)
  let _ := S.finite_toSet.to_subtype
  let f : germKernel G (ray c.1) → {g : V // g ∈ S} := fun a =>
    ⟨(a.val : V),List.mem_map.mpr ((I.kernel_list hc _).mp a.property)⟩
  exact Finite.of_injective f (fun a b he => Subtype.ext (Subtype.ext (congrArg (fun z : {g : V // g ∈ S} => z.val) he)))

theorem Input.positive_sound (I : Input G letters tab σ) {c : Positive}
    (hc : positive letters tab c = true) : Group.IsVirtuallyFree G :=
  finite_germKernel_virtuallyFree I.fg (I.kernel_finite hc)

theorem Input.positive_complete (I : Input G letters tab σ) (hv : Group.IsVirtuallyFree G) :
    ∃ c, positive letters tab c = true := by
  obtain ⟨x,hx⟩ := (virtuallyFree_iff_exists_finite_germKernel I.fg).mp hv
  obtain ⟨y,hy,hf⟩ := periodic_germ_witness I.fg hx
  obtain ⟨r,rfl⟩ := ray_complete hy
  let L := (program letters tab r).grammar
  have hfin : (L.values (eval σ) startNode).Finite := by
    let _ := hf
    apply (finite_range (fun g : germKernel G (ray r) => ((g : G) : V))).subset
    rintro z ⟨w,hw,rfl⟩
    exact ⟨⟨⟨_,I.member w⟩,(germ_grammar I.alphabet I.table r w).mp hw⟩,rfl⟩
  obtain ⟨b,hb⟩ := closed_exists L (tableEq tab) (eval σ) (eval_append σ)
    (tableEq_correct I.table) hfin
  exact ⟨(r,b),hb⟩

/-- The empty word occurs in the start list by stage two. Its decorated
symbol generates the word problem. -/
theorem Input.identity_fibre (I : Input G letters tab σ) {c : Positive}
    (hc : positive letters tab c = true) (w : List T) :
    (wordGrammar letters tab c).Derives (identityStart T) w ↔ eval σ w = 1 := by
  let L := (program letters tab c.1).grammar
  have h := of_decide_eq_true (show decide (L.ClosedAt (tableEq tab) startNode c.2.1
    (tracked L c.2)) = true from hc)
  have he : [] ∈ L.stage c.2.1 startNode := by
    have hnil : L.Derives startNode [] := (germ_grammar I.alphabet I.table c.1 []).mpr
      (by rw [eval_nil]; exact (branch_one _).mem_identityLocus (mem_prefix _ 0))
    have hn : 2 ≤ c.2.1 := by
      obtain ⟨v,hv,_⟩ := L.covers _ (eval σ) (eval_append σ) (tableEq_correct I.table) h hnil h.1
      by_contra hn
      have hh : c.2.1 = 0 ∨ c.2.1 = 1 := by omega
      rcases hh with hh | hh
      · simp [hh] at hv
      · rw [hh,Grammar.mem_stage_succ,List.mem_append,Grammar.mem_sweep] at hv
        simp [L,Program.grammar,startNode,List.mem_map] at hv
    have hm : [] ∈ L.stage 1 (none,[],[]) := by
      rw [Grammar.mem_stage_succ,List.mem_append,Grammar.mem_sweep]
      exact .inr (.inl (List.mem_append_left _ (List.mem_map.mpr
        ⟨[],mem_short.mpr (Nat.zero_le _),rfl⟩)))
    have hr : (startNode,(none,[],[])) ∈ L.copies :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨0,(machine_valid c.1).start,
        List.mem_flatMap.mpr ⟨([],[]),List.mem_product.mpr ⟨mem_short.mpr (Nat.zero_le _),
          mem_short.mpr (Nat.zero_le _)⟩,List.mem_cons_self⟩⟩)
    apply L.stage_mono hn
    rw [Grammar.mem_stage_succ,List.mem_append,Grammar.mem_sweep]
    exact .inr (.inr (.inl ⟨_,hr,hm⟩))
  constructor
  · intro hd
    exact (L.decorate_sound _ (eval σ) (eval_append σ) (tableEq_correct I.table) hd).2
  · intro hw
    have hd := (germ_grammar I.alphabet I.table c.1 w).mpr
      (by rw [hw]; exact (branch_one _).mem_identityLocus (mem_prefix _ 0))
    exact L.decorate_complete _ (eval σ) (eval_append σ) (tableEq_correct I.table) h hd h.1 he hw

end Trichotomy.Algorithm
