import M10LoopCorrect

/-! Executable operations on literal lists of prefix substitutions.
A table may have redundant rows. Correctness requires valid branches
and full source coverage. -/
namespace Trichotomy.Algorithm
abbrev Table := List (Word × Word)

structure Represents (A : Table) (g : V) : Prop where
  row : ∀ p q, (p,q) ∈ A → Branch g p q
  total : ∀ x : Cantor, ∃ p q, (p,q) ∈ A ∧ x ∈ PiNat.wordCylinder p

def treeTable (D R : BinaryTree Unit) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) : Table :=
  List.ofFn fun i => (D.leafAddr i, R.leafAddr (σ i))

theorem treeTable_correct (D R : BinaryTree Unit) (σ : Fin D.numLeaves ≃ Fin R.numLeaves) :
    Represents (treeTable D R σ) (ThompsonGroupV.mkTreePair D R σ) := by
  constructor
  · intro p q h
    obtain ⟨i,he⟩ := List.mem_ofFn.mp h
    cases he
    exact ThompsonGroupV.mkTreePair_smul_prependWord D R σ i
  · intro x
    exact ⟨_,_,List.mem_ofFn.mpr ⟨D.leafIdx x,rfl⟩,D.mem_wordCylinder_leafAddr_leafIdx x⟩

def flip (A : Table) : Table := A.map Prod.swap

def cross (a b : Word × Word) : Table :=
  (if a.1 <+: b.2 then [(b.1, a.2 ++ b.2.drop a.1.length)] else []) ++
  (if b.2 <+: a.1 then [(b.1 ++ a.1.drop b.2.length, a.2)] else [])

def compose (A B : Table) : Table := (A.flatMap fun a => B.flatMap (cross a)).dedup
def ident : Table := [([],[])]

theorem prefix_drop {p q : Word} (h : p <+: q) : p ++ q.drop p.length = q := by
  have he := List.prefix_iff_eq_take.mp h
  exact (congrArg (· ++ q.drop p.length) he).trans (List.take_append_drop _ _)

variable {A B : Table} {g h : V}

theorem Represents.flip (ha : Represents A g) : Represents (flip A) g⁻¹ := by
  constructor
  · intro p q hr
    obtain ⟨⟨u,v⟩,hu,he⟩ := List.mem_map.mp hr
    cases he
    exact (ha.row _ _ hu).inv
  · intro x
    obtain ⟨p,q,hr,hx⟩ := ha.total (g⁻¹ • x)
    refine ⟨q,p,List.mem_map.mpr ⟨_,hr,rfl⟩,?_⟩
    simpa using (ha.row _ _ hr).smul_mem hx

theorem Represents.compose (ha : Represents A g) (hb : Represents B h) :
    Represents (compose A B) (g*h) := by
  constructor
  · intro p q hr
    rw [Algorithm.compose,List.mem_dedup] at hr
    obtain ⟨⟨a,b⟩,hab,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨⟨c,d⟩,hcd,hr⟩ := List.mem_flatMap.mp hr
    have hg := ha.row _ _ hab
    have hh := hb.row _ _ hcd
    simp only [cross,List.mem_append] at hr
    rcases hr with hr | hr
    · split at hr
      next hpre =>
        have he : (p,q) = (c,b ++ d.drop a.length) := List.mem_singleton.mp hr
        cases he
        have hf := hg.refine (d.drop a.length)
        rw [prefix_drop hpre] at hf
        exact hf.comp hh
      next => simp at hr
    · split at hr
      next hpre =>
        have he : (p,q) = (c ++ a.drop d.length,b) := List.mem_singleton.mp hr
        cases he
        have hf := hh.refine (a.drop d.length)
        rw [prefix_drop hpre] at hf
        exact hg.comp hf
      next => simp at hr
  · intro x
    obtain ⟨c,d,hcd,hx⟩ := hb.total x
    obtain ⟨a,b,hab,hy⟩ := ha.total (h • x)
    have hh := hb.row _ _ hcd
    have hz := hh.smul_mem hx
    simp only [Algorithm.compose,List.mem_dedup]
    rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hy hz with hpre | hpre
    · refine ⟨c,b ++ d.drop a.length,List.mem_flatMap.mpr ⟨_,hab,
        List.mem_flatMap.mpr ⟨_,hcd,List.mem_append_left _ ?_⟩⟩,hx⟩
      simp [hpre]
    · refine ⟨c ++ a.drop d.length,b,List.mem_flatMap.mpr ⟨_,hab,
        List.mem_flatMap.mpr ⟨_,hcd,List.mem_append_right _ ?_⟩⟩,hh.mem_refine_of_smul_mem hx ?_⟩
      · simp [hpre]
      · rwa [prefix_drop hpre]

theorem represents_ident : Represents ident 1 := by
  constructor
  · intro p q h
    cases List.mem_singleton.mp h
    exact branch_one _
  · intro x
    exact ⟨[],[],List.mem_singleton_self _,⟨x,by simp⟩⟩

def isId (A : Table) := A.all fun r => r.1 == r.2
def same (A B : Table) := isId (compose A (flip B))

theorem Represents.isId_iff (ha : Represents A g) : isId A = true ↔ g = 1 := by
  simp only [isId,List.all_eq_true,beq_iff_eq]
  constructor
  · intro hall
    apply FaithfulSMul.eq_of_smul_eq_smul (α := Cantor)
    intro x
    obtain ⟨p,q,hr,hx⟩ := ha.total x
    have he : p = q := hall _ hr
    subst q
    rw [one_smul]
    exact smul_eq_of_mem_identityLocus ((ha.row _ _ hr).mem_identityLocus hx)
  · rintro rfl ⟨p,q⟩ hr
    exact (branch_one p).target_eq (ha.row _ _ hr)

theorem Represents.same_iff (ha : Represents A g) (hb : Represents B h) :
    same A B = true ↔ g = h := (ha.compose hb.flip).isId_iff.trans mul_inv_eq_one

variable {T : Type}

def wordTable (tab : T → Table) : List T → Table
  | [] => ident
  | t::w => compose (tab t) (wordTable tab w)

theorem wordTable_correct {tab : T → Table} {σ : T → V}
    (ht : ∀ t, Represents (tab t) (σ t)) (w : List T) :
    Represents (wordTable tab w) (eval σ w) := by
  induction w with
  | nil => exact represents_ident
  | cons t w ih => exact (ht t).compose ih

def tableEq (tab : T → Table) (u v : List T) := same (wordTable tab u) (wordTable tab v)

theorem tableEq_correct {tab : T → Table} {σ : T → V}
    (ht : ∀ t, Represents (tab t) (σ t)) (u v : List T) :
    tableEq tab u v = true ↔ eval σ u = eval σ v :=
  (wordTable_correct ht u).same_iff (wordTable_correct ht v)

end Trichotomy.Algorithm
