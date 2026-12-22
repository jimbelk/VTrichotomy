import M10Basis
import M10Normalize
import M10RayEquality

/-! Section 9.5. Entry points for ordinary finite lists of tree pairs.
The Boolean test and the additional output search may be run independently. -/
namespace Trichotomy.Algorithm

/-- A prefix table, with completeness and bijectivity carried by its data. -/
structure Entry where
  domain : BinaryTree Unit
  target : BinaryTree Unit
  bij : Fin domain.numLeaves ≃ Fin target.numLeaves

def Entry.rows (d : Entry) : Table := treeTable d.domain d.target d.bij
noncomputable def Entry.value (d : Entry) : V := ThompsonGroupV.mkTreePair d.domain d.target d.bij

def rows (D : List Entry) (i : Fin D.length) : Table := (D.get i).rows
noncomputable def generators (D : List Entry) (i : Fin D.length) : V := (D.get i).value

theorem rows_correct (D : List Entry) (i : Fin D.length) :
    Represents (rows D i) (generators D i) := treeTable_correct _ _ _

theorem valid (D : List Entry) : ValidTables (rows D) := ⟨_,rows_correct D⟩

def virtuallyFree (D : List Entry) : Bool := decideVF (rows D) (valid D)

theorem virtuallyFree_correct (D : List Entry) :
    virtuallyFree D = true ↔ Group.IsVirtuallyFree (generated (generators D)) :=
  decideVF_correct (rows_correct D)

theorem wordHyperbolic_correct (D : List Entry) :
    virtuallyFree D = true ↔ TauCeti.IsWordHyperbolicGroup (generated (generators D)) :=
  decideHyperbolic_correct (rows_correct D)

variable {n : ℕ}

theorem grammar_for_germs {t : Fin n → Table} {f : Fin n → V}
    (h : ∀ i, Represents (t i) (f i)) (c : RayCode) (w : List (Letter n)) :
    w ∈ ((program (alphabet n) (tables t) c).grammar.toCFG Program.startNode).language ↔
      ray c ∈ identityLocus (eval (signed f) w) :=
  (Grammar.toCFG_iff ..).trans (germ_grammar alphabet_all (signed_correct h) c w)

/-- Test an explicit rank-zero candidate first. This takes care of the
empty generating family and short lists generating very small finite groups. -/
def simpleTrial (n : ℕ) : BasisTrial (Letter n) :=
  ⟨0,Fin.elim0,(alphabet n).map (fun a => [a]),[[]],(0,0,[]),2,[]⟩

/-- Test the original generators themselves as an index-one basis. -/
def originalTrial (n : ℕ) : BasisTrial (Letter n) :=
  ⟨n,fun i => [(i,true)],[],(alphabet n).map (fun a => [a]),(0,0,[]),4,[]⟩

def tryOriginal (t : Fin n → Table) : Bool :=
  n == 1 && decide ((program (alphabet n) (tables t) (0,0,[])).depth ≤ 2) &&
    basisCheck (alphabet n) (tables t) (originalTrial n)

def basisResult (t : Fin n → Table) (h : ValidTables t) (hy : decideVF t h = true) :
    BasisTrial (Letter n) :=
  if basisCheck (alphabet n) (tables t) (simpleTrial n) then simpleTrial n
  else if tryOriginal t then originalTrial n else findBasis t h hy

theorem basisResult_correct {t : Fin n → Table} {f : Fin n → V}
    (h : ∀ i, Represents (t i) (f i)) (hy : decideVF t ⟨f,h⟩ = true) :
    let d := basisResult t ⟨f,h⟩ hy
    BasisOutput (literal_input h) d.2.1 ([] :: d.2.2.1) := by
  unfold basisResult
  split
  next hc => exact (literal_input h).basis_sound hc
  next =>
    split
    next ht =>
      rw [tryOriginal,Bool.and_eq_true] at ht
      exact (literal_input h).basis_sound ht.2
    next => exact findBasis_correct h hy

/-- Keep one witness word for each distinct group element. -/
def distinctWords {T : Type} (tab : T → Table) : List (List T) → List (List T)
  | [] => []
  | w::ws =>
    if ws.any (fun v => tableEq tab v w) then distinctWords tab ws
    else w :: distinctWords tab ws

theorem distinctWords_correct {T : Type} {tab : T → Table} {σ : T → V}
    (ht : ∀ t, Represents (tab t) (σ t)) (ws : List (List T)) :
    ((distinctWords tab ws).map (eval σ)).Nodup ∧
    ∀ z, (∃ w ∈ ws, eval σ w = z) ↔ ∃ w ∈ distinctWords tab ws, eval σ w = z := by
  classical
  have he : (distinctWords tab ws).map (eval σ) = (ws.map (eval σ)).dedup := by
    induction ws with
    | nil => simp [distinctWords]
    | cons w ws ih =>
      rw [distinctWords,List.map_cons]
      have hm : (ws.any (fun v => tableEq tab v w)) = true ↔ eval σ w ∈ ws.map (eval σ) := by
        simp only [List.any_eq_true,tableEq_correct ht,List.mem_map]
      split
      next h => rw [ih,List.dedup_cons_of_mem (hm.mp h)]
      next h => rw [List.map_cons,ih,List.dedup_cons_of_notMem (mt hm.mpr h)]
  constructor
  · rw [he]; exact List.nodup_dedup _
  · intro z
    rw [← List.mem_map,← List.mem_map,he,List.mem_dedup]

structure Output (n : ℕ) where
  point : RayCode
  kernel : List (List (Letter n))
  grammar : Grammar (Node × List (Letter n)) (Letter n)
  rank : ℕ
  basis : Fin rank → List (Letter n)
  representatives : List (List (Letter n))

def details (D : List Entry) (yes : virtuallyFree D = true) : Output D.length :=
  let t := rows D
  let c := certificate t (valid D)
  let p := c.getLeft (show c.isLeft = true from yes)
  let b := basisResult t (valid D) yes
  ⟨p.1,distinctWords (tables t) (kernelList (alphabet D.length) (tables t) p),
   wordGrammar (alphabet D.length) (tables t) p,b.1,b.2.1,[] :: b.2.2.1⟩

def Output.cfg (o : Output n) : ContextFreeGrammar (Letter n) :=
  o.grammar.toCFG (identityStart _)

def CorrectOutput (D : List Entry) (o : Output D.length) : Prop :=
  let G := generated (generators D)
  let σ := signed (generators D)
  EventuallyPeriodic (ray o.point) ∧ Finite (germKernel G (ray o.point)) ∧
  (o.kernel.map (eval σ)).Nodup ∧
  (∀ g : G, g ∈ germKernel G (ray o.point) ↔ ∃ w ∈ o.kernel, eval σ w = (g : V)) ∧
  (∀ w, w ∈ o.cfg.language ↔ eval σ w = 1) ∧
  BasisOutput (literal_input (rows_correct D)) o.basis o.representatives

theorem details_correct (D : List Entry) (yes : virtuallyFree D = true) :
    CorrectOutput D (details D yes) := by
  let c := certificate (rows D) (valid D)
  have hc : c.isLeft = true := yes
  have hget (u : Trial D.length) (h : u.isLeft = true) : u = .inl (u.getLeft h) := by
    cases u with
    | inl => rfl
    | inr => cases h
  have he := hget c hc
  obtain ⟨hp,hf,hk,hw⟩ := positive_outputs (rows_correct D) he
  have hd := distinctWords_correct (signed_correct (rows_correct D))
    (kernelList (alphabet D.length) (tables (rows D)) (c.getLeft hc))
  refine ⟨hp,hf,hd.1,fun g => (hk g).trans (hd.2 _),fun w => ?_,basisResult_correct (rows_correct D) yes⟩
  exact (Grammar.toCFG_iff ..).trans (hw w)

def solve (D : List Entry) : Option (Output D.length) :=
  if h : virtuallyFree D = true then some (details D h) else none

theorem solve_correct (D : List Entry) :
    ((solve D).isSome = true ↔ Group.IsVirtuallyFree (generated (generators D))) ∧
    ((solve D).isSome = true ↔ TauCeti.IsWordHyperbolicGroup (generated (generators D))) ∧
    (∀ o, solve D = some o → CorrectOutput D o) := by
  have he : (solve D).isSome = true ↔ virtuallyFree D = true := by
    unfold solve
    split <;> simp_all
  refine ⟨he.trans (virtuallyFree_correct D),he.trans (wordHyperbolic_correct D),?_⟩
  intro o h
  unfold solve at h
  split at h
  next hy => cases h; exact details_correct D hy
  next => cases h

end Trichotomy.Algorithm
