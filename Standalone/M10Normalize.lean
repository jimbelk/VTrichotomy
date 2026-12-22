import M10CFG
import M10Fibres

/-! Compile unrestricted finite right-hand sides into binary productions.
A suffix of a right-hand side serves as a temporary nonterminal.
The input is an explicit list of rules, so no ordering of an abstract
finite set has to be chosen during execution. -/
namespace Trichotomy.Algorithm
variable {N T : Type}
abbrev Phrase (T N : Type) := List (Symbol T N)

def suffixes (rs : List (ContextFreeRule T N)) : List (Phrase T N) :=
  rs.flatMap fun r => r.output.tails

def terminalRules : Phrase T N → List (Phrase T N × List T)
  | .terminal t :: _ => [([.terminal t],[t])]
  | _ => []

def splitRules : Phrase T N → List (Phrase T N × Phrase T N × Phrase T N)
  | x::xs => [(x::xs,[x],xs)]
  | [] => []

def normalize (rs : List (ContextFreeRule T N)) : Grammar (Phrase T N) T where
  leaves := ([],[]) :: (suffixes rs).flatMap terminalRules
  copies := rs.map fun r => ([.nonterminal r.input],r.output)
  forks := (suffixes rs).flatMap splitRules

variable (rs : List (ContextFreeRule T N))

theorem build_phrase {s : Phrase T N} (hs : s ∈ suffixes rs) {w : List T}
    (h : Reads (fun a => (normalize rs).Derives [.nonterminal a]) s w) :
    (normalize rs).Derives s w := by
  induction s generalizing w with
  | nil =>
    change w = [] at h
    subst w
    exact .leaf List.mem_cons_self
  | cons a s ih =>
    have ht : s ∈ suffixes rs := by
      obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp hs
      exact List.mem_flatMap.mpr ⟨r,hr,(List.mem_tails _ _).mpr
        ((List.suffix_cons _ _).trans ((List.mem_tails _ _).mp hx))⟩
    have hr : (a::s,[a],s) ∈ (normalize rs).forks :=
      List.mem_flatMap.mpr ⟨_,hs,List.mem_cons_self⟩
    cases a with
    | terminal t =>
      obtain ⟨v,hv,rfl⟩ := h
      exact .fork (u := [t]) hr (.leaf (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨_,hs,List.mem_cons_self⟩))) (ih ht hv)
    | nonterminal a =>
      obtain ⟨u,v,hu,hv,rfl⟩ := h
      exact .fork hr hu (ih ht hv)

theorem normalize_iff (g : ContextFreeGrammar T) (rules : List (ContextFreeRule T g.NT))
    (hrules : ∀ r, r ∈ rules ↔ r ∈ g.rules) (w : List T) :
    (normalize rules).Derives [.nonterminal g.initial] w ↔ w ∈ g.language := by
  constructor
  · have aux {a : Phrase T g.NT} {v : List T} (h : (normalize rules).Derives a v) :
        g.Derives a (v.map Symbol.terminal) := by
      induction h with
      | leaf hr =>
        rcases List.mem_cons.mp hr with he | hr
        · cases he; exact Relation.ReflTransGen.refl
        obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hr
        cases s with
        | nil => simp [terminalRules] at hs
        | cons a s =>
          cases a with
          | terminal t =>
            cases List.mem_singleton.mp hs
            exact Relation.ReflTransGen.refl
          | nonterminal => simp [terminalRules] at hs
      | copy hr _ ih =>
        obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
        have hm := (hrules r).mp hr
        cases he
        exact ContextFreeGrammar.Produces.trans_derives
          ⟨r,hm,ContextFreeRule.Rewrites.input_output⟩ ih
      | fork hr _ _ ih ik =>
        obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hr
        cases s with
        | nil => simp [splitRules] at hs
        | cons a s =>
          cases List.mem_singleton.mp hs
          rw [List.map_append]
          exact (ContextFreeGrammar.Derives.append_right ih _).trans
            (ContextFreeGrammar.Derives.append_left ik _)
    exact fun h => aux h
  · intro h
    apply reads_of_cfg g (fun a => (normalize rules).Derives [.nonterminal a]) _ h
    intro r hr v hv
    have hm := (hrules r).mpr hr
    exact .copy (List.mem_map.mpr ⟨r,hm,rfl⟩) (build_phrase rules
      (List.mem_flatMap.mpr ⟨r,hm,(List.mem_tails _ _).mpr (List.suffix_refl _)⟩) hv)

theorem arbitrary_grammar_saturation (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (rules : List (ContextFreeRule T g.NT))
    (hrules : ∀ r, r ∈ rules ↔ r ∈ g.rules)
    {J : Type} [Group J] (ev : List T → J) (mul : ∀ u v, ev (u ++ v) = ev u * ev v)
    (test : List T → List T → Bool) (hs : ∀ u v, test u v = true ↔ ev u = ev v) :
    (∃ n, (normalize rules).saturated test [.nonterminal g.initial] n = true) ↔
      (ev '' (g.language : Set (List T))).Finite := by
  rw [(normalize rules).halts_iff test ev mul hs]
  have he : (normalize rules).values ev [.nonterminal g.initial] = ev '' (g.language : Set (List T)) := by
    ext z
    change (∃ w, (normalize rules).Derives [.nonterminal g.initial] w ∧ ev w = z) ↔
      ∃ w, w ∈ g.language ∧ ev w = z
    simp only [normalize_iff g rules hrules]
  rw [he]

end Trichotomy.Algorithm
