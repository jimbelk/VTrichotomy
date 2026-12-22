import M10Tables
import M10Periodic

namespace Trichotomy.Algorithm

/-- A preperiod, a period minus one, and their concatenated digits.
Missing digits default to zero, so every code denotes a ray. -/
abbrev RayCode := ℕ × ℕ × Word

def machine (c : RayCode) : Stream where
  states := List.range (c.1 + c.2.1 + 1)
  bit := fun i => c.2.2[i]?.getD false
  next := fun i => if i < c.1 + c.2.1 then i+1 else c.1

def Stream.read (r : Stream) (i : ℕ) : Cantor := fun n => r.bit (r.next^[n] i)
def ray (c : RayCode) := (machine c).read 0

theorem machine_valid (c : RayCode) : (machine c).Valid (machine c).read := by
  constructor
  · simp [machine]
  · intro i hi
    simp only [machine,List.mem_range] at *
    split <;> omega
  · intro i _; rfl
  · intro i _
    funext n
    change (machine c).bit ((machine c).next^[n+1] i) = _
    rw [Function.iterate_succ_apply]
    rfl

theorem ray_period (c : RayCode) : ∀ n : ℕ, c.1 ≤ n →
    ray c (n + (c.2.1+1)) = ray c n := by
  let f := (machine c).next
  have he (n : ℕ) (hn : n ≤ c.1 + c.2.1) : f^[n] 0 = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      exact ite_eq_left (show n < c.1 + c.2.1 by omega)
  have hc : f^[c.1 + (c.2.1+1)] 0 = f^[c.1] 0 := by
    rw [← Nat.add_assoc,Function.iterate_succ_apply',he _ le_rfl,he _ (by omega)]
    exact ite_eq_right (lt_irrefl _)
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  change (machine c).bit (f^[c.1+k+(c.2.1+1)] 0) = (machine c).bit (f^[c.1+k] 0)
  rw [Nat.add_comm c.1 k,Nat.add_assoc,Function.iterate_add_apply,hc,Function.iterate_add_apply]

theorem ray_periodic (c : RayCode) : EventuallyPeriodic (ray c) :=
  ⟨c.1,c.2.1+1,by omega,ray_period c⟩

theorem ray_complete {x : Cantor} (h : EventuallyPeriodic x) : ∃ c : RayCode, ray c = x := by
  obtain ⟨k,p,hp,h⟩ := h
  cases p with
  | zero => omega
  | succ p =>
    let c : RayCode := (k,p,List.ofFn fun i : Fin (k+p+1) => x i.val)
    have he (n : ℕ) (hn : n ≤ k+p) : (machine c).next^[n] 0 = n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply',ih (by omega)]
        exact ite_eq_left (show n < k+p by omega)
    refine ⟨c,?_⟩
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n ≤ k+p
      · change (machine c).bit ((machine c).next^[n] 0) = _
        rw [he n hn]
        change (List.ofFn fun i : Fin (k+p+1) => x i.val)[n]?.getD false = _
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),List.getElem_ofFn]
        rfl
      · let m := n-(p+1)
        have hm : k ≤ m := by dsimp [m]; omega
        have hh : n = m + (p+1) := by dsimp [m]; omega
        have hi := ih m (by omega)
        rw [hh,h m hm,← hi]
        exact ray_period c m hm

variable {T : Type}

def controlDepth : List (T × Word × Word) → ℕ
  | [] => 0
  | (_,p,q)::es => max (max p.length q.length) (controlDepth es)

theorem depth_correct {es : List (T × Word × Word)} {t : T} {p q : Word}
    (h : (t,p,q) ∈ es) : p.length ≤ controlDepth es ∧ q.length ≤ controlDepth es := by
  induction es with
  | nil => simp at h
  | cons e es ih =>
    obtain ⟨a,b,c⟩ := e
    rw [controlDepth]
    rcases List.mem_cons.mp h with he | he
    · cases he; omega
    · have := ih he; omega

def program (letters : List T) (tab : T → Table) (c : RayCode) : Program T :=
  let edges := letters.flatMap fun t => (tab t).map fun r => (t,r.2,r.1)
  ⟨controlDepth edges,edges,machine c⟩

theorem program_valid {letters : List T} {tab : T → Table} {σ : T → V}
    (hl : ∀ t, t ∈ letters) (ht : ∀ t, Represents (tab t) (σ t)) (c : RayCode) :
    (program letters tab c).Valid σ := by
  constructor
  · intro t p q hr
    obtain ⟨t',_,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨⟨a,b⟩,hab,he⟩ := List.mem_map.mp hr
    cases he
    exact (ht _).row _ _ hab
  · intro t x
    obtain ⟨p,q,hr,hx⟩ := (ht t).flip.total x
    obtain ⟨⟨a,b⟩,hab,he⟩ := List.mem_map.mp hr
    cases he
    have hmem : (t,b,a) ∈ (program letters tab c).edges :=
      List.mem_flatMap.mpr ⟨t,hl _,List.mem_map.mpr ⟨_,hab,rfl⟩⟩
    have hle := depth_correct hmem
    exact ⟨_,_,hmem,hle.1,hle.2,hx⟩

theorem germ_grammar {letters : List T} {tab : T → Table} {σ : T → V}
    (hl : ∀ t, t ∈ letters) (ht : ∀ t, Represents (tab t) (σ t)) (c : RayCode)
    (w : List T) : (program letters tab c).grammar.Derives Program.startNode w ↔
      ray c ∈ identityLocus (eval σ w) :=
  Program.identity_germ_grammar (program_valid hl ht c) (machine_valid c) w

end Trichotomy.Algorithm
