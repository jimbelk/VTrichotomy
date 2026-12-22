import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Logic.Equiv.List

/-! A finite grammar in binary form, with terminal strings (including ε)
and unit productions. Derivation trees give the language semantics.
All sweeps compute lists of terminal words. -/
namespace Trichotomy.Algorithm
structure Grammar (N T : Type) where
  leaves : List (N × List T)
  copies : List (N × N)
  forks : List (N × N × N)

namespace Grammar
variable {N T : Type} (g : Grammar N T)

inductive Derives : N → List T → Prop
  | leaf {a w} : (a,w) ∈ g.leaves → Derives a w
  | copy {a b w} : (a,b) ∈ g.copies → Derives b w → Derives a w
  | fork {a b c u v} : (a,b,c) ∈ g.forks → Derives b u → Derives c v → Derives a (u ++ v)

variable [DecidableEq N]

def sweep (E : N → List (List T)) (a : N) : List (List T) :=
  (g.leaves.filter (fun r => r.1 == a)).map Prod.snd ++
  (g.copies.filter (fun r => r.1 == a)).flatMap (fun r => E r.2) ++
  (g.forks.filter (fun r => r.1 == a)).flatMap
    (fun r => (E r.2.1).flatMap fun u => (E r.2.2).map (u ++ ·))

theorem mem_sweep (E : N → List (List T)) (a : N) (w : List T) :
    w ∈ g.sweep E a ↔ (a,w) ∈ g.leaves ∨
    (∃ b, (a,b) ∈ g.copies ∧ w ∈ E b) ∨
    ∃ b c, (a,b,c) ∈ g.forks ∧ ∃ u ∈ E b, ∃ v ∈ E c, u ++ v = w := by
  simp only [sweep,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_filter,
    beq_iff_eq,Prod.exists]
  grind

/-- Store a finite set of values of a function, with the original function
as a fallback. The use of a list avoids any hashing assumptions. -/
def readMemo {B : Type} (f : N → B) : List (N × B) → N → B
  | [], a => f a
  | (x,v)::xs, a => if a = x then v else readMemo f xs a

def memo {B : Type} (keys : List N) (f : N → B) : List (N × B) :=
  keys.map fun a => (a,f a)

theorem memo_eq {B : Type} (keys : List N) (f : N → B) :
    readMemo f (memo keys f) = f := by
  induction keys with
  | nil => rfl
  | cons a xs ih =>
    funext b
    change (if b = a then f a else readMemo f (memo xs f) b) = f b
    rw [ih]
    split <;> simp_all

def heads : List N :=
  (g.leaves.map Prod.fst ++ g.copies.map Prod.fst ++ g.forks.map Prod.fst).dedup

variable [DecidableEq T]

/-- Force construction of the table before passing it on to the next sweep. -/
def stageData : ℕ → (N → List (List T)) × List (N × List (List T))
  | 0 => (fun _ => [], [])
  | n+1 =>
    let z := stageData n
    let E := readMemo z.1 z.2
    let next := fun a => (E a ++ g.sweep E a).dedup
    (next, memo g.heads next)

def stage (n : ℕ) : N → List (List T) :=
  let z := g.stageData n
  readMemo z.1 z.2

@[simp] theorem stage_zero : g.stage 0 = fun _ => [] := rfl

theorem mem_stage_succ {a : N} {w : List T} {n : ℕ} :
    w ∈ g.stage (n+1) a ↔ w ∈ g.stage n a ++ g.sweep (g.stage n) a := by
  simp only [stage,stageData,memo_eq,List.mem_dedup]

theorem stage_sound {a : N} {w : List T} {n : ℕ} (h : w ∈ g.stage n a) : g.Derives a w := by
  induction n generalizing a w with
  | zero => simp at h
  | succ n ih =>
    rw [mem_stage_succ,List.mem_append,mem_sweep] at h
    rcases h with h | h | ⟨b,hb,h⟩ | ⟨b,c,hf,u,hu,v,hv,rfl⟩
    · exact ih h
    · exact .leaf h
    · exact .copy hb (ih h)
    · exact .fork hf (ih hu) (ih hv)

theorem stage_mono {a : N} {w : List T} {m n : ℕ} (hmn : m ≤ n)
    (h : w ∈ g.stage m a) : w ∈ g.stage n a := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => rw [mem_stage_succ]; exact List.mem_append_left _ ih

theorem stage_complete {a : N} {w : List T} (h : g.Derives a w) : ∃ n, w ∈ g.stage n a := by
  induction h with
  | leaf hr => exact ⟨1,g.mem_stage_succ.mpr (List.mem_append_right _ ((g.mem_sweep _ _ _).mpr (.inl hr)))⟩
  | copy hr _ ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1,?_⟩
    rw [mem_stage_succ,List.mem_append,mem_sweep]
    exact .inr (.inr (.inl ⟨_,hr,hn⟩))
  | fork hr _ _ ih ik =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := ik
    refine ⟨max n m + 1,?_⟩
    rw [mem_stage_succ,List.mem_append,mem_sweep]
    exact .inr (.inr (.inr ⟨_,_,hr,_,g.stage_mono (le_max_left _ _) hn,_,
      g.stage_mono (le_max_right _ _) hm,rfl⟩))

def symbols (s : N) : List N :=
  s :: (g.leaves.map Prod.fst ++ g.copies.flatMap (fun r => [r.1,r.2]) ++
    g.forks.flatMap (fun r => [r.1,r.2.1,r.2.2]))

omit [DecidableEq N] [DecidableEq T] in
theorem derives_symbol {a : N} {w : List T} (s : N) (h : g.Derives a w) :
    a ∈ g.symbols s := by
  cases h with
  | leaf hr => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨_,hr,rfl⟩)))
  | copy hr _ => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,hr,by simp⟩)))
  | fork hr _ _ => exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,hr,by simp⟩))

end Grammar
end Trichotomy.Algorithm
