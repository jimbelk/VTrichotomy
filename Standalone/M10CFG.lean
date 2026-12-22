import M10Grammar
import Mathlib.Computability.ContextFreeGrammar

/-! Interpretation of the finite grammar format in Mathlib's ordinary
context-free rewriting semantics. -/
namespace Trichotomy.Algorithm
variable {N T : Type}

/-- Interpret a sentential form by concatenating terminal languages. -/
def Reads (D : N → List T → Prop) : List (Symbol T N) → List T → Prop
  | [] => fun w => w = []
  | .terminal t :: s => fun w => ∃ v, Reads D s v ∧ w = t :: v
  | .nonterminal a :: s => fun w => ∃ u v, D a u ∧ Reads D s v ∧ w = u ++ v

theorem reads_append (D : N → List T → Prop) (s t : List (Symbol T N)) (w : List T) :
    Reads D (s ++ t) w ↔ ∃ u v, Reads D s u ∧ Reads D t v ∧ w = u ++ v := by
  induction s generalizing w with
  | nil => simp [Reads]
  | cons x s ih =>
    cases x with
    | terminal a =>
      simp only [List.cons_append,Reads,ih]
      constructor
      · rintro ⟨_,⟨u,v,hu,hv,rfl⟩,rfl⟩
        exact ⟨_,v,⟨u,hu,rfl⟩,hv,rfl⟩
      · rintro ⟨_,v,⟨u,hu,rfl⟩,hv,rfl⟩
        exact ⟨_,⟨u,v,hu,hv,rfl⟩,rfl⟩
    | nonterminal a =>
      simp only [List.cons_append,Reads,ih]
      constructor
      · rintro ⟨u,_,hu,⟨v,r,hv,hr,rfl⟩,rfl⟩
        exact ⟨_,r,⟨u,v,hu,hv,rfl⟩,hr,(List.append_assoc ..).symm⟩
      · rintro ⟨_,r,⟨u,v,hu,hv,rfl⟩,hr,rfl⟩
        exact ⟨u,_,hu,⟨v,r,hv,hr,rfl⟩,List.append_assoc ..⟩

theorem reads_terminals (D : N → List T → Prop) (u w : List T) :
    Reads D (u.map Symbol.terminal) w ↔ w = u := by
  induction u generalizing w with
  | nil => rfl
  | cons a u ih => simp [Reads,ih]

theorem reads_single (D : N → List T → Prop) (a : N) (w : List T) :
    Reads D [.nonterminal a] w ↔ D a w := by simp [Reads]

theorem reads_of_cfg (g : ContextFreeGrammar T) (D : g.NT → List T → Prop)
    (h : ∀ r ∈ g.rules, ∀ w, Reads D r.output w → D r.input w)
    {w : List T} (hw : w ∈ g.language) : D g.initial w := by
  have step {a b : List (Symbol T g.NT)} (hp : g.Produces a b) (hb : Reads D b w) :
      Reads D a w := by
    obtain ⟨r,hr,hp⟩ := hp
    obtain ⟨p,q,rfl,rfl⟩ := hp.exists_parts
    obtain ⟨_,v,ha,hv,rfl⟩ := (reads_append _ _ _ _).mp hb
    obtain ⟨u,t,hu,ht,rfl⟩ := (reads_append _ _ _ _).mp ha
    exact (reads_append _ _ _ _).mpr ⟨_,v,(reads_append _ _ _ _).mpr
      ⟨u,t,hu,(reads_single _ _ _).mpr (h r hr _ ht),rfl⟩,hv,rfl⟩
  have lift {a b : List (Symbol T g.NT)} (hd : g.Derives a b) :
      Reads D b w → Reads D a w := by
    induction hd with
    | refl => exact id
    | tail _ hp ih => exact fun hb => ih (step hp hb)
  exact (reads_single _ _ _).mp (lift ((g.mem_language_iff w).mp hw)
    ((reads_terminals D w w).mpr rfl))

namespace Grammar
variable [DecidableEq N] [DecidableEq T] (g : Grammar N T) (s : N)

def asRules : List (ContextFreeRule T N) :=
  g.leaves.map (fun r => ⟨r.1,r.2.map Symbol.terminal⟩) ++
  g.copies.map (fun r => ⟨r.1,[.nonterminal r.2]⟩) ++
  g.forks.map (fun r => ⟨r.1,[.nonterminal r.2.1,.nonterminal r.2.2]⟩)

def toCFG : ContextFreeGrammar T := ⟨N,s,g.asRules.toFinset⟩

theorem toCFG_iff (w : List T) : w ∈ (g.toCFG s).language ↔ g.Derives s w := by
  let G := g.toCFG s
  constructor
  · intro h
    have check (r : ContextFreeRule T N) (hr : r ∈ g.asRules) (v : List T)
        (hv : Reads g.Derives r.output v) : g.Derives r.input v := by
      simp only [asRules,List.mem_append,List.mem_map] at hr
      rcases hr with (⟨⟨a,u⟩,hr,rfl⟩ | ⟨⟨a,b⟩,hr,rfl⟩) | ⟨⟨a,b,c⟩,hr,rfl⟩
      · obtain rfl := (reads_terminals _ _ _).mp hv
        exact .leaf hr
      · exact .copy hr ((reads_single _ _ _).mp hv)
      · obtain ⟨u,v,hu,hv,rfl⟩ := hv
        exact .fork hr hu ((reads_single _ _ _).mp hv)
    exact reads_of_cfg G g.Derives (fun r hr =>
      check r ((List.mem_toFinset (l := g.asRules)).mp hr)) h
  · have step (r : ContextFreeRule T N) (hr : r ∈ g.asRules) :
        G.Derives [.nonterminal r.input] r.output :=
      ContextFreeGrammar.Produces.single ⟨r,(List.mem_toFinset (l := g.asRules)).mpr hr,
        ContextFreeRule.Rewrites.input_output⟩
    have run {a : N} {u : List T} (hd : g.Derives a u) :
        G.Derives [.nonterminal a] (u.map Symbol.terminal) := by
      induction hd with
      | leaf hr =>
        exact step _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,hr,rfl⟩)))
      | copy hr _ ih =>
        exact (step _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_,hr,rfl⟩)))).trans ih
      | fork hr _ _ ih ik =>
        rw [List.map_append]
        exact (step _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hr,rfl⟩))).trans
          ((ContextFreeGrammar.Derives.append_right ih [_]).trans
            (ContextFreeGrammar.Derives.append_left ik _))
    exact fun h => run h

end Grammar
end Trichotomy.Algorithm
