import M10Grammar
import LiftedTree

/-! A direct context-free grammar for returns in the lifted prefix tree.
The finite control p describes a stored prefix, and the vertex underneath
it represents the remaining ray and its signed height. -/
namespace Trichotomy.Algorithm

def short : ℕ → List Word
  | 0 => [[]]
  | k+1 => [] :: ((short k).map (false :: ·) ++ (short k).map (true :: ·))

@[simp] theorem mem_short {p : Word} {k : ℕ} : p ∈ short k ↔ p.length ≤ k := by
  induction k generalizing p with
  | zero => simp [short]
  | succ k ih =>
    cases p with
    | nil => simp [short]
    | cons b p => cases b <;> simp [short,ih]

structure Stream where
  states : List ℕ
  bit : ℕ → Bool
  next : ℕ → ℕ

structure Program (T : Type) where
  depth : ℕ
  edges : List (T × Word × Word)
  ray : Stream

abbrev Node := Option ℕ × Word × Word

def allModes (r : Stream) : List (Option ℕ) := none :: r.states.map some

namespace Program
variable {T : Type} (P : Program T)

def controls : List Word := short P.depth

def heads : List (Word × Word) := P.controls.product P.controls

def popRules : List (Node × Node) :=
  P.heads.flatMap fun (p,q) => [false,true].map fun b =>
    ((none,p ++ [b],q ++ [b]),(none,p,q))

def tailRules : List (Node × Node) :=
  P.ray.states.flatMap fun i => P.heads.flatMap fun (p,q) =>
    [((some i,p,q),(none,p,q)),
     ((some i,p,q),(some (P.ray.next i),p ++ [P.ray.bit i],q ++ [P.ray.bit i]))]

def grammar : Grammar Node T where
  leaves := (P.controls.map fun p => ((none,p,p),[])) ++
    P.edges.map fun (t,p,q) => ((none,p,q),[t])
  copies := P.popRules ++ P.tailRules
  forks := (allModes P.ray).flatMap fun i => P.heads.flatMap fun (p,q) =>
    P.controls.map fun r => ((i,p,q),(i,p,r),(i,r,q))

abbrev D (i : Option ℕ) (p q : Word) (w : List T) := P.grammar.Derives (i,p,q) w

theorem refl {p : Word} (hp : p.length ≤ P.depth) : P.D none p p [] :=
  .leaf (List.mem_append_left _ (List.mem_map.mpr ⟨p,mem_short.mpr hp,rfl⟩))

theorem edge {p q : Word} {t : T} (hr : (t,p,q) ∈ P.edges) : P.D none p q [t] :=
  .leaf (List.mem_append_right _ (List.mem_map.mpr ⟨_,hr,rfl⟩))

theorem join {p r q : Word} {i : Option ℕ} {u v : List T} (hi : i ∈ allModes P.ray)
    (hp : p.length ≤ P.depth) (hr : r.length ≤ P.depth) (hq : q.length ≤ P.depth)
    (hu : P.D i p r u) (hv : P.D i r q v) : P.D i p q (u ++ v) :=
  .fork (List.mem_flatMap.mpr ⟨_,hi,List.mem_flatMap.mpr
    ⟨(p,q),List.mem_product.mpr ⟨mem_short.mpr hp,mem_short.mpr hq⟩,
      List.mem_map.mpr ⟨r,mem_short.mpr hr,rfl⟩⟩⟩) hu hv

theorem lift {p q : Word} {u : List T} (hp : p.length ≤ P.depth) (hq : q.length ≤ P.depth)
    (b : Bool) (h : P.D none p q u) : P.D none (p ++ [b]) (q ++ [b]) u :=
  .copy (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨(p,q),List.mem_product.mpr ⟨mem_short.mpr hp,mem_short.mpr hq⟩,
      List.mem_map.mpr ⟨b,by cases b <;> simp,rfl⟩⟩)) h

theorem specialize {p q : Word} {u : List T} {i : ℕ} (hi : i ∈ P.ray.states)
    (hp : p.length ≤ P.depth) (hq : q.length ≤ P.depth)
    (h : P.D none p q u) : P.D (some i) p q u :=
  .copy (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨i,hi,List.mem_flatMap.mpr ⟨(p,q),List.mem_product.mpr ⟨mem_short.mpr hp,mem_short.mpr hq⟩,
      List.mem_cons_self⟩⟩)) h

theorem descend {p q : Word} {u : List T} {i : ℕ} (hi : i ∈ P.ray.states)
    (hp : p.length ≤ P.depth) (hq : q.length ≤ P.depth)
    (h : P.D (some (P.ray.next i)) (p ++ [P.ray.bit i]) (q ++ [P.ray.bit i]) u) :
    P.D (some i) p q u :=
  .copy (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨i,hi,List.mem_flatMap.mpr ⟨(p,q),List.mem_product.mpr ⟨mem_short.mpr hp,mem_short.mpr hq⟩,
      List.mem_cons_of_mem _ List.mem_cons_self⟩⟩)) h

end Program
end Trichotomy.Algorithm
