import M9ClosedSurfaces
import M10Final
open Trichotomy Trichotomy.Algorithm TauCeti

namespace OtherAudit
open scoped Pointwise


section
variable {G : Type*} [Group G]

noncomputable def imageIso {A : Type*} [Group A] (f : A →* G)
    (hf : Function.Injective f) : A ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

theorem actualSubgroup {A : Type*} [Group A] :
    Trichotomy.EmbedsIn A G ↔ ∃ H : Subgroup G, Nonempty (H ≃* A) := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f.range,⟨(imageIso f hf).symm⟩⟩
  · rintro ⟨H,⟨e⟩⟩
    exact ⟨H.subtype.comp e.symm.toMonoidHom,H.subtype_injective.comp e.symm.injective⟩

theorem vfExact [Group.FG G] :
    Group.IsVirtuallyFree G ↔
      ∃ (H : Subgroup G) (r : ℕ), Finite (G ⧸ H) ∧ Nonempty (FreeGroup (Fin r) ≃* H) := by
  simp only [Group.isVirtuallyFree_iff_exists_mulEquiv_freeGroupFin G,
    Subgroup.finiteIndex_iff_finite_quotient]


def Thin (A : Type*) [Group A] : Prop :=
  ∃ S : Set A, S.Finite ∧ 1 ∈ S ∧ S⁻¹ = S ∧ Subgroup.closure S = ⊤ ∧
  ∃ δ : ℕ, let C := SimpleGraph.mulCayley S
           ∀ ⦃x y z⦄ ⦃p : C.Walk x y⦄ ⦃q : C.Walk x z⦄ ⦃r : C.Walk z y⦄,
             p.length = C.dist x y → q.length = C.dist x z → r.length = C.dist z y →
             ∀ w ∈ p.support, ∃ u, (u ∈ q.support ∨ u ∈ r.support) ∧ C.dist w u ≤ δ

theorem metric (S : Set G) (h : Group.IsFiniteSymmGenSet S) :
    @Metric.IsGromovHyperbolic G h.wordMetricSpace.toPseudoMetricSpace ↔
      (SimpleGraph.mulCayley S).IsRipsHyperbolic := by
  have eq : h.wordMetricSpace = h.connected_mulCayley.metricSpace := by
    apply MetricSpace.ext
    apply Dist.ext
    funext a b
    rw [h.wordMetricSpace_dist, SimpleGraph.Connected.metricSpace_dist_eq,
      h.dist_mulCayley_eq_cayleyWordDist]
  rw [eq]
  exact h.connected_mulCayley.isRipsHyperbolic_iff_isGromovHyperbolic.symm

theorem thinExact : IsWordHyperbolicGroup G ↔ Thin G := by
  constructor
  · rintro ⟨_,S,h,H⟩
    obtain ⟨δ,_,hs⟩ := (metric S h).mp H
    exact ⟨S,h.finite,h.one_mem,h.inv_eq_self,h.closure_eq_top,δ,hs⟩
  · rintro ⟨S,hf,h1,hi,hg,δ,hs⟩
    have h : Group.IsFiniteSymmGenSet S := ⟨hf,h1,hi,hg⟩
    exact ⟨h.fg,S,h,(metric S h).mpr ⟨δ,h.connected_mulCayley,hs⟩⟩

def FreeIndex (A : Type*) [Group A] : Prop :=
  ∃ (H : Subgroup A) (r : ℕ), Finite (A ⧸ H) ∧ Nonempty (FreeGroup (Fin r) ≃* H)

def NoPlane (A : Type*) [Group A] : Prop :=
  ¬ ∃ H : Subgroup A, Nonempty (H ≃* Multiplicative (ℤ × ℤ))

def NoLamps (A : Type*) [Group A] : Prop :=
  ∀ p : ℕ, Nat.Prime p → ¬ ∃ H : Subgroup A,
    Nonempty (H ≃* StandardRestrictedWreathProduct (Multiplicative (ZMod p)) (Multiplicative ℤ))

def TorsionCondition (A : Type*) [Group A] : Prop :=
  ∀ T : Subgroup A, (∀ t : T, ∃ n : ℕ, 0 < n ∧ t ^ n = 1) → Finite T

def AbelianCondition (A : Type*) [Group A] : Prop :=
  ∀ B : Subgroup A, (∀ a b : B, a*b = b*a) →
    ∃ C : Subgroup B, (∃ c : C, Subgroup.zpowers c = ⊤) ∧ Finite (B ⧸ C)

theorem plane : NoZ2 G ↔ NoPlane G := not_congr actualSubgroup
theorem lamps : NoPrimeLamplighter G ↔ NoLamps G :=
  forall_congr' fun _ => forall_congr' fun _ => not_congr actualSubgroup

theorem torsion : NoInfiniteTorsion G ↔ TorsionCondition G := by
  simp only [NoInfiniteTorsion,TorsionCondition,isOfFinOrder_iff_pow_eq_one]

theorem abelian : AllAbelianVirtuallyCyclic G ↔ AbelianCondition G := by
  simp only [AllAbelianVirtuallyCyclic,AbelianCondition,isMulCommutative_iff,
    Group.isVirtuallyCyclic_iff,isCyclic_iff_exists_zpowers_eq_top,
    Subgroup.finiteIndex_iff_finite_quotient]
end

def LocalId (g : V) (x : ℕ → Bool) : Prop :=
  ∃ U : Set (ℕ → Bool), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, g.val y = y

theorem localExact (g : V) (x : Cantor) : x ∈ identityLocus g ↔ LocalId g x := by
  constructor
  · intro hx
    exact ⟨_,(isClopen_identityLocus g).isOpen,hx,fun _ hy => smul_eq_of_mem_identityLocus hy⟩
  · rintro ⟨U,hu,hx,h⟩
    exact identityLocus_of_open_fix hu h hx

def Small (G : Subgroup V) (x : Cantor) := {g : G | LocalId g.val x}.Finite

theorem small (G : Subgroup V) (x : Cantor) : Finite (germKernel G x) ↔ Small G x := by
  unfold Small
  simp only [← localExact, ← Set.finite_coe_iff]
  rfl

theorem six (G : Subgroup V) (h : ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤) :
    (FreeIndex G ↔ Thin G) ∧
    (FreeIndex G ↔ NoPlane G ∧ TorsionCondition G) ∧
    (FreeIndex G ↔ AbelianCondition G) ∧
    (FreeIndex G ↔ NoPlane G ∧ NoLamps G) ∧
    (FreeIndex G ↔ ∃ x : ℕ → Bool, Small G x) := by
  let _ : Group.FG G := Group.isMulFG_iff.mpr h
  have hh := characterizations_of_virtual_freeness (G := G) (Group.isMulFG_iff.mpr h)
  simpa only [FreeIndex, vfExact,thinExact,plane,lamps,torsion,abelian,small] using hh

theorem tuple {G : Subgroup V} (fg : G.FG) (hz : NoPlane G)
    {M : Set Cantor} (closed : IsClosed M)
    (inv : ∀ g : G, ∀ x ∈ M, g.val.val x ∈ M)
    {r : ℕ} (hr : 0 < r) (t : Fin r → Cantor) (m : ∀ i, t i ∈ M)
    (hk : {g : G | ∀ i, LocalId g.val (t i)}.Finite) :
    M.Nonempty ∧ (∃ x ∈ M, Small G x) ∧ FreeIndex G := by
  let _ : Group.FG G := (Group.fg_iff_subgroup_fg G).mpr fg
  have h : Finite (jointKernel G t) := by
    change Finite ↥{g : G | g ∈ jointKernel G t}
    simpa only [Set.finite_coe_iff,mem_jointKernel,mem_germKernel,localExact] using hk
  obtain ⟨⟨x,hx,hf⟩,hv⟩ := finite_tuple_criterion fg (plane.mpr hz) closed
    (fun g x hx => inv g x hx) ⟨r,hr,t,m,h⟩
  exact ⟨⟨_,m ⟨0,hr⟩⟩,⟨x,hx,(small G x).mp hf⟩,vfExact.mp hv⟩

def NoTorsion (A : Type*) [Group A] : Prop :=
  ∀ a : A, ∀ n : ℕ, 0 < n → a^n = 1 → a = 1

theorem tf {A : Type*} [Group A] (h : NoTorsion A) : IsMulTorsionFree A := by
  apply isMulTorsionFree_iff_not_isOfFinOrder.mpr
  intro a ha ho
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ho
  exact ha (h a n hn he)

theorem dichotomy {G : Subgroup V} (fg : G.FG) (h : NoTorsion G) :
    (∃ I : Type, Nonempty (FreeGroup I ≃* G)) ∨
    (∃ H : Subgroup G, Nonempty (H ≃* Multiplicative (ℤ × ℤ))) := by
  let _ := tf h
  rcases torsionFree_free_or_Z2 fg with hf|hz
  · exact .inl ⟨_,⟨IsFreeGroup.mulEquiv G⟩⟩
  · exact .inr (actualSubgroup.mp hz)

theorem tfThin {G : Subgroup V} (h : NoTorsion G) (thin : Thin G) :
    ∃ I : Type, Nonempty (FreeGroup I ≃* G) := by
  let _ := tf h
  let _ := torsionFree_wordHyperbolic_subgroup_isFreeGroup (G := G) (thinExact.mpr thin)
  exact ⟨_,⟨IsFreeGroup.mulEquiv G⟩⟩

open TauCeti.SurfaceGroup

noncomputable def orient (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  (List.ofFn fun i : Fin g =>
    let a : FreeGroup (Fin g ⊕ Fin g) := FreeGroup.of (.inl i)
    let b : FreeGroup (Fin g ⊕ Fin g) := FreeGroup.of (.inr i)
    a⁻¹ * b⁻¹ * a * b).prod

noncomputable def crosscaps (g : ℕ) : FreeGroup (Fin g) :=
  (List.ofFn fun i : Fin g => FreeGroup.of i ^ 2).prod

theorem orientIso (g : ℕ) :
    Nonempty (Orientable g 0 ≃* PresentedGroup {orient g}) := by
  let e := (OrientableGenerator.equivSum g 0).trans (Equiv.sumEmpty _ _)
  have he : FreeGroup.freeGroupCongr e '' {orientableRelator g 0} = {orient g} := by
    rw [Set.image_singleton]
    simp only [orientableRelator,orientableWord,List.ofFn_zero,List.prod_nil,mul_one,
      map_list_prod,List.map_ofFn,Function.comp_def,map_mul,map_inv,orient]
    rfl
  unfold Orientable
  rw [← he]
  exact ⟨PresentedGroup.equivPresentedGroup _ e⟩

theorem crosscapIso (g : ℕ) :
    Nonempty (Nonorientable g 0 ≃* PresentedGroup {crosscaps g}) := by
  let e := (NonorientableGenerator.equivSum g 0).trans (Equiv.sumEmpty _ _)
  have he : FreeGroup.freeGroupCongr e '' {nonorientableRelator g 0} = {crosscaps g} := by
    rw [Set.image_singleton]
    simp only [nonorientableRelator,nonorientableWord,List.ofFn_zero,List.prod_nil,mul_one,
      map_list_prod,List.map_ofFn,Function.comp_def,map_pow,crosscaps]
    rfl
  unfold Nonorientable
  rw [← he]
  exact ⟨PresentedGroup.equivPresentedGroup _ e⟩

theorem orientNoInjection {g : ℕ} (hg : 2 ≤ g) (f : PresentedGroup {orient g} →* V) :
    ¬ Function.Injective f := by
  obtain ⟨e⟩ := orientIso g
  exact fun hf => orientable_closed_surface_not_embedsIn_V hg
    ⟨f.comp e.toMonoidHom,hf.comp e.injective⟩

theorem crosscapNoInjection {g : ℕ} (hg : 3 ≤ g) (f : PresentedGroup {crosscaps g} →* V) :
    ¬ Function.Injective f := by
  obtain ⟨e⟩ := crosscapIso g
  exact fun hf => nonorientable_closed_surface_not_embedsIn_V hg
    ⟨f.comp e.toMonoidHom,hf.comp e.injective⟩

theorem allInputs (G : Subgroup V) :
    G.FG ↔ ∃ D : List Entry, generated (generators D) = G := by
  constructor
  · intro hg
    obtain ⟨S,hS,hfin⟩ := (Subgroup.fg_iff G).mp hg
    obtain ⟨n,f,hf⟩ := hfin.fin_embedding
    have hex (i : Fin n) : ∃ d : Entry, d.value = f i := by
      obtain ⟨A,B,e,he⟩ := ThompsonGroupV.exists_mkTreePair (f i)
      exact ⟨⟨A,B,e⟩,he⟩
    choose d hd using hex
    refine ⟨List.ofFn d,?_⟩
    have hr : Set.range (generators (List.ofFn d)) = Set.range f := by
      ext g
      constructor
      · rintro ⟨i,rfl⟩
        simp only [generators,List.get_ofFn,hd]
        exact ⟨_,rfl⟩
      · rintro ⟨i,rfl⟩
        obtain ⟨k,hk⟩ := List.mem_iff_get.mp (show d i ∈ List.ofFn d from List.mem_ofFn.mpr ⟨i,rfl⟩)
        exact ⟨k,by rw [generators,hk,hd]⟩
    rw [generated,hr,hf,hS]
  · rintro ⟨D,rfl⟩
    exact (literal_input (rows_correct D)).fg

def Full {n : ℕ} (u : Fin n → Word) :=
  (⋃ i, PiNat.wordCylinder (u i)) = Set.univ ∧
  Pairwise (fun i j => Disjoint (PiNat.wordCylinder (u i)) (PiNat.wordCylinder (u j)))

theorem leaves {n : ℕ} {u : Fin n → Word} (h : Full u) :
    ∃ (D : BinaryTree Unit) (e : Fin n ≃ Fin D.numLeaves), ∀ i, D.leafAddr (e i) = u i := by
  classical
  let S := Finset.univ.image u
  have sep : (S : Set Word).Pairwise PiNat.Incomparable := by
    intro x hx y hy hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact PiNat.disjoint_wordCylinder_iff_incomparable.mp (h.2 (mt (congrArg u) hn))
  obtain ⟨D,hd,_⟩ := BinaryTree.exists_unique_tree_of_cone_partition sep (by simpa [S] using h.1)
  have ex (i : Fin n) : ∃ p, D.leafAddr p = u i := by
    apply BinaryTree.mem_leaves_iff_exists_leafAddr.mp
    rw [← List.mem_toFinset,hd]
    exact Finset.mem_image_of_mem u (Finset.mem_univ _)
  choose e he using ex
  have bij : Function.Bijective e := by
    constructor
    · intro i j hij
      by_contra hn
      obtain ⟨x,hx⟩ := PiNat.wordCylinder_nonempty (α := Bool) (u i)
      exact Set.disjoint_left.mp (h.2 hn) hx (by rwa [← he j,← hij,he])
    · intro p
      have hp := List.mem_toFinset.mpr (D.leafAddr_mem_leaves p)
      rw [hd] at hp
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hp
      exact ⟨i,D.leafAddr_injective ((he i).trans hi)⟩
  exact ⟨D,Equiv.ofBijective e bij,he⟩

def ProperTable (a : Table) :=
  Full (fun i => (a.get i).1) ∧ Full (fun i => (a.get i).2)

theorem tableEntry {a : Table} (ha : ProperTable a) :
    ∃ d : Entry, Represents a d.value := by
  obtain ⟨D,e,he⟩ := leaves ha.1
  obtain ⟨R,k,hk⟩ := leaves ha.2
  refine ⟨⟨D,R,e.symm.trans k⟩,?_,?_⟩
  · intro p q hp
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
    intro ξ
    have row := ThompsonGroupV.mkTreePair_smul_prependWord D R (e.symm.trans k) (e i) ξ
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,he,hk,hi] at row
    exact row
  · intro x
    have hx : x ∈ ⋃ i, PiNat.wordCylinder (a.get i).1 := by rw [ha.1.1]; trivial
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨_,_,List.mem_iff_get.mpr ⟨i,Prod.eta _ |>.symm⟩,hi⟩

theorem rawValid {n : ℕ} (t : Fin n → Table) (ht : ∀ i, ProperTable (t i)) :
    ValidTables t := by
  choose d hd using fun i => tableEntry (ht i)
  exact ⟨fun i => (d i).value,hd⟩

theorem singleMeaning {a : Table} {g h : V} (hg : Represents a g) (hh : Represents a h) :
    g = h := by
  apply Subtype.ext
  apply Homeomorph.ext
  intro x
  obtain ⟨u,v,hm,ξ,rfl⟩ := hg.total x
  exact (hg.row u v hm ξ).trans (hh.row u v hm ξ).symm

theorem rawDecides {n : ℕ} (t : Fin n → Table) (ht : ∀ i, ProperTable (t i))
    (f : Fin n → V) (h : ∀ i, Represents (t i) (f i)) :
    (decideVF t (rawValid t ht) = true ↔ FreeIndex (Subgroup.closure (Set.range f))) ∧
    (decideVF t (rawValid t ht) = true ↔ Thin (Subgroup.closure (Set.range f))) := by
  let _ : Group.FG (generated f) := (Group.fg_iff_subgroup_fg _).mpr (literal_input h).fg
  exact ⟨(decideVF_correct h).trans vfExact, (decideHyperbolic_correct h).trans thinExact⟩

def Periodic (x : Cantor) := ∃ k p : ℕ, 0 < p ∧ ∀ n ≥ k, x (n+p) = x n

theorem periodicWitness {G : Subgroup V} (fg : G.FG) {x : Cantor} (h : Small G x) :
    (∃ c : RayCode, Periodic (ray c) ∧ Small G (ray c)) ∧
    (NoTorsion G → ∃ c : RayCode, ∀ g : G, LocalId g.val (ray c) ↔ g = 1) := by
  have hf := (small G x).mpr h
  constructor
  · obtain ⟨y,hp,hk⟩ := periodic_germ_witness fg hf
    obtain ⟨c,rfl⟩ := ray_complete hp
    exact ⟨c,hp,(small G _).mp hk⟩
  · intro ht
    let _ := tf ht
    obtain ⟨y,hp,hk⟩ := periodic_trivial_germ_witness fg hf
    obtain ⟨c,rfl⟩ := ray_complete hp
    refine ⟨c,fun g => ?_⟩
    rw [← localExact,← mem_germKernel,hk,Subgroup.mem_bot]

noncomputable def readWord {n : ℕ} (f : Fin n → V) (w : List (Letter n)) :=
  (w.map fun l => if l.2 = true then f l.1 else (f l.1)⁻¹).prod

theorem readExact {n : ℕ} (f : Fin n → V) :
    eval (signed f) = readWord f := by
  have l : signed f = fun t => if t.2 = true then f t.1 else (f t.1)⁻¹ := by
    funext t
    rcases t with ⟨i,b⟩
    cases b <;> rfl
  rw [l]
  rfl

theorem germLanguage {n : ℕ} {t : Fin n → Table} {f : Fin n → V}
    (h : ∀ i, Represents (t i) (f i)) {x : Cantor} (hp : Periodic x) :
    ∃ c : RayCode, ray c = x ∧
      (∀ w, w ∈ ((program (alphabet n) (tables t) c).grammar.toCFG Program.startNode).language ↔
         LocalId (readWord f w) x) ∧
      (reducedTest (program (alphabet n) (tables t) c).grammar = true ↔
         ∃ w, w ≠ [] ∧ FreeGroup.IsReduced w ∧ LocalId (readWord f w) x) := by
  obtain ⟨c,rfl⟩ := ray_complete hp
  refine ⟨c,rfl,?_,?_⟩
  · intro w
    rw [grammar_for_germs h,localExact,readExact]
  · simpa only [localExact,readExact] using reduced_germ_test h c

theorem fibres {T J : Type} [Group J] [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] (rules : List (ContextFreeRule T g.NT))
    (hr : ∀ r, r ∈ rules ↔ r ∈ g.rules)
    (ev : List T → J) (mul : ∀ u v, ev (u ++ v) = ev u * ev v)
    (test : List T → List T → Bool) (hs : ∀ u v, test u v = true ↔ ev u = ev v) :
    let L := Algorithm.normalize rules
    let s := [Symbol.nonterminal g.initial]
    ((∃ n, L.saturated test s n = true) ↔ (ev '' (g.language : Set (List T))).Finite) ∧
    ∀ n, L.saturated test s n = true →
      (∀ z, z ∈ (L.stage n s).map ev ↔ ∃ w, w ∈ g.language ∧ ev w = z) ∧
      ∀ v ∈ L.stage n s, v ∈ g.language ∧
        ∀ w, w ∈ ((L.decorate test n).toCFG (s,v)).language ↔ w ∈ g.language ∧ ev w = ev v := by
  intro L s
  refine ⟨arbitrary_grammar_saturation g rules hr ev mul test hs,fun n h => ⟨?_,?_⟩⟩
  · intro z
    have H := Set.ext_iff.mp (L.lists_values test ev mul hs h) z
    change (∃ w, L.Derives s w ∧ ev w = z) ↔ z ∈ (L.stage n s).map ev at H
    simpa only [L,s,normalize_iff g rules hr] using H.symm
  · intro v hv
    refine ⟨(normalize_iff g rules hr _).mp (L.stage_sound hv),fun w => ?_⟩
    rw [Grammar.toCFG_iff,L.fibre_iff test ev mul hs h hv]
    exact and_congr_left' (normalize_iff g rules hr w)

theorem lengthSign {g : V} {u v : Word} (h : Branch g u v) (ξ : Cantor) :
    displacement g (PiNat.prependWord u ξ) = (v.length : ℤ) - (u.length : ℤ) :=
  h.displacement_eq ⟨ξ,rfl⟩

def MatrixTest (a b : V) (x y : Cantor) :=
  a*b = b*a ∧ Periodic x ∧ Periodic y ∧
  a.val x = x ∧ b.val x = x ∧ a.val y = y ∧ b.val y = y ∧
  displacement a x * displacement b y - displacement b x * displacement a y ≠ 0

def Trap (s t : V) (W : Set Cantor) :=
  let S := closure {x : Cantor | s.val x ≠ x}
  s ≠ 1 ∧ IsClopen W ∧ Disjoint S W ∧ (∀ ⦃x⦄, x ∈ S → t.val x ∈ W) ∧
    (∀ ⦃x⦄, x ∈ W → t.val x ∈ W)

open scoped commutatorElement in
theorem obstruction {G : Subgroup V} (fg : G.FG) :
    (¬ FreeIndex G ↔
      (∃ a b : G, ∃ x y : Cantor, MatrixTest a.val b.val x y) ∨
      (∃ s t : G, ∃ W : List Word, Trap s.val t.val (region W))) ∧
    (NoPlane G → ¬ FreeIndex G →
      ∃ s t : G, ∃ W : List Word, Trap s.val t.val (region W) ∧ s.val ∈ ⁅G,G⁆ ∧ Nat.Prime (orderOf s)) := by
  let _ : Group.FG G := (Group.fg_iff_subgroup_fg G).mpr fg
  have H : ¬ FreeIndex G ↔ ¬Group.IsVirtuallyFree G := not_congr vfExact.symm
  constructor
  · rw [H,finite_geometric_obstructions fg]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨s,t,W,h⟩
      obtain ⟨w,rfl⟩ := region_complete h.2.1
      exact ⟨s,t,w,h⟩
    · rintro ⟨s,t,w,h⟩
      exact ⟨s,t,_,h⟩
  · intro hz hv
    obtain ⟨s,t,W,h,hd,hp⟩ := prime_derived_trap fg (plane.mpr hz) (H.mp hv)
    obtain ⟨w,rfl⟩ := region_complete h.2.1
    exact ⟨s,t,w,h,hd,hp⟩

theorem searches (D : List Entry) :
    let T := tables (rows D)
    let L := alphabet D.length
    ((∃ c, positive L T c = true) ↔ virtuallyFree D = true) ∧
    ((∃ d, negative T d = true) ↔ virtuallyFree D = false) ∧
    (virtuallyFree D = true → ∃ b, basisCheck L T b = true) ∧
    trial (rows D) (certificate (rows D) (valid D)) = true := by
  intro T L
  let I := literal_input (rows_correct D)
  refine ⟨?_,?_,fun h => I.basis_complete ((virtuallyFree_correct D).mp h),certificate_passes _⟩
  · rw [virtuallyFree_correct]
    exact ⟨fun ⟨_,h⟩ => I.positive_sound h,I.positive_complete⟩
  · rw [← Bool.not_eq_true, virtuallyFree_correct]
    exact ⟨fun ⟨_,h⟩ => I.negative_sound h,I.negative_complete⟩

theorem decision (D : List Entry) :
    let G := Subgroup.closure (Set.range (generators D))
    (virtuallyFree D = true ↔ FreeIndex G) ∧
    (virtuallyFree D = true ↔ Thin G) ∧
    ((∃ o, solve D = some o) ↔ FreeIndex G) ∧
    (solve D = none ↔ ¬ Thin G) := by
  let _ : Group.FG (generated (generators D)) :=
    (Group.fg_iff_subgroup_fg _).mpr (literal_input (rows_correct D)).fg
  have H := solve_correct D
  refine ⟨(virtuallyFree_correct D).trans vfExact,(wordHyperbolic_correct D).trans thinExact,
    ?_,?_⟩
  · exact Option.isSome_iff_exists.symm.trans (H.1.trans vfExact)
  · have hh := not_congr (H.2.1.trans thinExact)
    exact Option.not_isSome_iff_eq_none.symm.trans hh

theorem output (D : List Entry) (o : Output D.length) (h : solve D = some o) :
    let G := Subgroup.closure (Set.range (generators D))
    let v := readWord (generators D)
    let x := ray o.point
    (∀ n ≥ o.point.1, x (n + (o.point.2.1+1)) = x n) ∧
    {g : G | LocalId g.val x}.Finite ∧
    (o.kernel.map v).Nodup ∧
    (∀ g : V, g ∈ o.kernel.map v ↔ g ∈ G ∧ LocalId g x) ∧
    (∀ w, w ∈ o.cfg.language ↔ v w = 1) ∧
    (∀ w, v w ∈ G) ∧
    ∃ (H : Subgroup G) (e : FreeGroup (Fin o.rank) ≃* H),
      Finite (G ⧸ H) ∧
      (∀ i, (e (FreeGroup.of i)).val.val = v (o.basis i)) ∧
      ∀ g : G, ∃ r ∈ o.representatives, ∃ a : H, g.val = v r * a.val.val := by
  intro G v x
  let I := literal_input (rows_correct D)
  have he : eval (signed (generators D)) = v := readExact _
  have mem (w) : v w ∈ G := by rw [← he]; exact I.member w
  obtain ⟨_,hf,hn,hk,hw,φ,hi,fi,hb,hr⟩ := (solve_correct D).2.2 o h
  rw [he] at hn hk hw hb
  refine ⟨ray_period _,(small G x).mp hf,hn,?_,hw,mem,φ.range,imageIso φ hi,
    Subgroup.finiteIndex_iff_finite_quotient.mp fi,?_,?_⟩
  · intro g
    rw [List.mem_map]
    constructor
    · rintro ⟨w,hm,rfl⟩
      exact ⟨mem w,(localExact _ _).mp ((hk ⟨_,mem w⟩).mpr ⟨w,hm,rfl⟩)⟩
    · rintro ⟨hg,hl⟩
      exact (hk ⟨g,hg⟩).mp ((localExact _ _).mpr hl)
  · exact hb
  · intro g
    obtain ⟨r,hm,z,hz⟩ := hr g
    refine ⟨r,hm,φ.rangeRestrict z,?_⟩
    rw [← he]
    exact congrArg Subtype.val hz

theorem decisionCoversAll :
    ∀ G : Subgroup V, G.FG → ∃ D : List Entry, generated (generators D) = G ∧
      (virtuallyFree D = true ↔ FreeIndex G) ∧ (virtuallyFree D = true ↔ Thin G) := by
  intro G h
  obtain ⟨D,rfl⟩ := (allInputs G).mp h
  exact ⟨D,rfl,(decision D).1,(decision D).2.1⟩

theorem anyGenerators {A : Type*} [Group A] :
    Thin A ↔ ∃ S : Set A, S.Finite ∧ Subgroup.closure S = ⊤ ∧
        (SimpleGraph.mulCayley S).IsRipsHyperbolic := by
  rw [← thinExact]
  constructor
  · rintro ⟨_,S,h,H⟩
    exact ⟨S,h.finite,h.closure_eq_top,(metric S h).mp H⟩
  · rintro ⟨S,hs,hg,H⟩
    let T := insert (1 : A) (S ∪ S⁻¹)
    have h : Group.IsFiniteSymmGenSet T := by
      refine ⟨(hs.union hs.inv).insert _,Set.mem_insert _ _,?_,?_⟩
      · ext a
        simp [T,Set.mem_inv,or_comm,or_assoc]
      · apply top_unique
        rw [← hg]
        exact Subgroup.closure_mono (fun _ hx => Set.mem_insert_of_mem _ (Or.inl hx))
    refine ⟨h.fg,T,h,(metric T h).mpr ?_⟩
    unfold T
    rw [SimpleGraph.mulCayley_insert_one, SimpleGraph.mulCayley_union,
      SimpleGraph.mulCayley_inv, sup_idem]
    exact H

theorem contraction {g : V} {u v : Word} (h : Branch g u (u ++ v)) (hv : v ≠ [])
    {Q : Set Cantor} (hQ : IsCompact Q) (hsub : Q ⊆ basin g (PiNat.wordCylinder u)) :
    let B := PiNat.wordCylinder u
    let ρ := (1/2 : ℝ)^v.length
    0 < ρ ∧ ρ < 1 ∧ Set.MapsTo (g • ·) B B ∧ IsOpen (basin g B) ∧
    (∀ x ∈ B, ∀ y ∈ B, cantorDist (g • x) (g • y) = ρ * cantorDist x y) ∧
    ∃ N : ℕ, (∀ x ∈ Q, g^N • x ∈ B) ∧
      ∀ n ≥ N, lipOn (g^n) Q ≤ ρ^(n-N) * lipOn (g^N) Q := by
  intro B ρ
  obtain ⟨N,hN,hc⟩ := h.uniform_contraction hQ hsub
  have hp : 0 < ρ := by unfold ρ; positivity
  refine ⟨hp,pow_lt_one₀ (by norm_num) (by norm_num) (List.length_pos_iff.mpr hv).ne',
    h.extension_mapsTo,isOpen_basin (PiNat.isOpen_wordCylinder _),?_,N,hN,?_⟩
  · intro x hx y hy
    simpa only [pow_one] using h.distance_pow hx hy 1
  · intro n hn
    exact lipOn_le_of_bound (mul_nonneg (pow_nonneg hp.le _) (lipOn_nonneg _ _))
      (hc n hn _ (lipOn_bound _ _))

theorem endpointMeaning {G : Subgroup V} {a : V} (h : G) :
    h ∈ endpointKernel G a ↔
      ∀ x ∈ sinks a ∪ sources a, LocalId h.val x := by
  rw [mem_endpointKernel,activeFixed_eq]
  exact forall_congr' fun x => forall_congr' fun _ => localExact _ x

theorem persistence {G : Subgroup V} {k : ℕ} {u v : Fin k → Cantor}
    (h : v ∈ closure (Set.range fun g : G => fun i => g.val.val (u i)))
    (f : {g : G | ∀ i, LocalId g.val (u i)}.Finite) :
    {g : G | ∀ i, LocalId g.val (v i)}.Finite ∧
    Nat.card {g : G | ∀ i, LocalId g.val (v i)} ≤ Nat.card {g : G | ∀ i, LocalId g.val (u i)} := by
  have e (t : Fin k → Cantor) :
      {g : G | ∀ i, LocalId g.val (t i)} = {g : G | g ∈ jointKernel G t} := by
    ext g
    simp only [Set.mem_ofPred_eq,mem_jointKernel,mem_germKernel,localExact]
  rw [e] at f
  rw [e,e,← Set.finite_coe_iff]
  exact jointKernel_persistence (G := G) (T := u) (T' := v) h (Set.finite_coe_iff.mpr f)

theorem productOrder (n : ℕ) (l : List V) :
    powerProduct n l = (l.reverse.map (fun b => b^n)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [powerProduct,ih]

theorem ambientCriterion {G : Subgroup V} (hg : G.FG) {x : Cantor} (hf : Small G x) :
    FreeIndex G := by
  let _ := (Group.fg_iff_subgroup_fg G).mpr hg
  exact vfExact.mp (finite_germKernel_virtuallyFree hg ((small G x).mpr hf))

noncomputable def orientPlus (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  (List.ofFn fun i : Fin g =>
    let a : FreeGroup (Fin g ⊕ Fin g) := FreeGroup.of (.inl i)
    let b : FreeGroup (Fin g ⊕ Fin g) := FreeGroup.of (.inr i)
    a * b * a⁻¹ * b⁻¹).prod

noncomputable def invertLetters (A : Type) : FreeGroup A ≃* FreeGroup A :=
  let f := FreeGroup.lift fun a : A => (FreeGroup.of a)⁻¹
  have hh : f.comp f = MonoidHom.id _ := by
    ext a
    simp [f]
  have hi : Function.Involutive f := fun x => DFunLike.congr_fun hh x
  MulEquiv.ofBijective f hi.bijective

theorem plusIso (g : ℕ) :
    Nonempty (PresentedGroup {orient g} ≃* PresentedGroup {orientPlus g}) := by
  let e := invertLetters (Fin g ⊕ Fin g)
  have he (a : Fin g ⊕ Fin g) : e (FreeGroup.of a) = (FreeGroup.of a)⁻¹ :=
    FreeGroup.lift_apply_of (f := fun b : Fin g ⊕ Fin g => (FreeGroup.of b)⁻¹) (x := a)
  have hr : e '' {orient g} = {orientPlus g} := by
    simp only [Set.image_singleton,orient,map_list_prod,List.map_ofFn,Function.comp_def,
      map_mul,map_inv,he,inv_inv,orientPlus]
  refine ⟨QuotientGroup.congr (Subgroup.normalClosure {orient g})
    (Subgroup.normalClosure {orientPlus g}) e ?_⟩
  exact (Subgroup.map_normalClosure {orient g} e.toMonoidHom e.surjective).trans
    (congrArg Subgroup.normalClosure hr)

theorem plusNoInjection {g : ℕ} (hg : 2 ≤ g) (f : PresentedGroup {orientPlus g} →* V) :
    ¬ Function.Injective f := by
  obtain ⟨e⟩ := plusIso g
  exact fun hf => orientNoInjection hg (f.comp e.toMonoidHom) (hf.comp e.injective)

theorem identityRepresentative (D : List Entry) (o : Output D.length) (h : solve D = some o) :
    ∃ R, o.representatives = [] :: R := by
  unfold solve at h
  split at h
  next => cases h; exact ⟨_,rfl⟩
  next => cases h

theorem algorithmInvariant (D E : List Entry)
    (h : generated (generators D) = generated (generators E)) :
    virtuallyFree D = virtuallyFree E ∧ (solve D).isSome = (solve E).isSome := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [virtuallyFree_correct,virtuallyFree_correct,h]
  · apply Bool.eq_iff_iff.mpr
    rw [(solve_correct D).1,(solve_correct E).1,h]

theorem fullReindex {m n : ℕ} (e : Fin m ≃ Fin n) (u : Fin n → Word)
    (hu : Full u) : Full (fun i => u (e i)) := by
  constructor
  · apply Set.eq_univ_of_forall
    intro x
    have H : x ∈ ⋃ i, PiNat.wordCylinder (u i) := by rw [hu.1]; trivial
    obtain ⟨i,hx⟩ := Set.mem_iUnion.mp H
    exact Set.mem_iUnion.mpr ⟨e.symm i,by simpa using hx⟩
  · exact fun _ _ h => hu.2 (e.injective.ne h)

theorem entriesProper (d : Entry) : ProperTable d.rows := by
  have H (D : BinaryTree Unit) : Full D.leafAddr :=
    ⟨D.iUnion_wordCylinder_leafAddr,D.pairwise_disjoint_wordCylinder_leafAddr⟩
  let e := finCongr (show d.rows.length = d.domain.numLeaves by
    simp [Entry.rows,treeTable])
  have he (i : Fin d.rows.length) :
      d.rows.get i = (d.domain.leafAddr (e i),d.target.leafAddr (d.bij (e i))) := by
    exact List.get_ofFn (fun j => (d.domain.leafAddr j,d.target.leafAddr (d.bij j))) i
  unfold ProperTable
  simp only [he]
  exact ⟨fullReindex e _ (H _),fullReindex (e.trans d.bij) _ (H _)⟩

theorem standardReduced {n : ℕ} (w : List (Letter n)) :
    FreeGroup.IsReduced w ↔ w.IsChain (fun a b => a.1 = b.1 → a.2 = b.2) := Iff.rfl

theorem distance {x y : Cantor} (h : x ≠ y) :
    cantorDist x y = (1/2 : ℝ)^PiNat.firstDiff x y := PiNat.dist_eq_of_ne h

theorem allEndpoints (a : V) :
    sinks a ∪ sources a = {x : Cantor | a.val x = x ∧ ¬ LocalId a x} := by
  rw [← activeFixed_eq]
  simp only [← localExact]
  rfl

theorem periodicCode (x : Cantor) :
    Periodic x ↔ ∃ c : RayCode, ray c = x := by
  constructor
  · exact ray_complete
  · rintro ⟨c,rfl⟩
    exact ray_periodic c

theorem pointwiseTest (G : Subgroup V) (x : Cantor) (g : G) :
    g ∈ germKernel G x ↔
      ∃ u : List Bool, x ∈ PiNat.wordCylinder u ∧
        ∀ y ∈ PiNat.wordCylinder u, g.val.val y = y := by
  rw [mem_germKernel]
  constructor
  · intro hg
    obtain ⟨u,hb,hx⟩ := (mem_identityLocus_iff_branch _ _).mp hg
    refine ⟨u,hx,?_⟩
    rintro y ⟨ξ,rfl⟩
    exact hb ξ
  · rintro ⟨u,hx,hg⟩
    exact (localExact _ _).mpr ⟨_,PiNat.isOpen_wordCylinder u,hx,hg⟩

theorem stabilizerTrap :
    let g : V := ThompsonGroupV.dyadicShiftF
    let x : Cantor := fun _ => false
    let G := Subgroup.zpowers g
    Infinite G ∧ (∀ a : G, a.val.val x = x) ∧ germKernel G x = ⊥ ∧
      ¬ LocalId g x := by
  intro g x G
  have hx : x ∈ PiNat.wordCylinder [false] :=
    PiNat.mem_wordCylinder_iff.mpr (by
      intro i hi
      have hi0 : i = 0 := by simpa using hi
      subst i
      rfl)
  have br : Branch g [false] [false,false] := ThompsonGroupV.dyadicShiftF_smul_prependWord_false
  have d : displacement g x = 1 := by rw [br.displacement_eq hx]; decide
  have fx : g • x = x := by
    have hh : x ∉ ThompsonGroupV.movedSet g := by
      unfold g x
      rw [ThompsonGroupV.movedSet_dyadicShiftF]
      simp
    simpa [ThompsonGroupV.movedSet] using hh
  have height (n : ℤ) : displacement (g^n) x = n := by
    rw [displacement_zpow_of_fixed fx,d,mul_one]
  refine ⟨?_,?_,?_,?_⟩
  · apply Infinite.of_injective (fun n : ℤ => (⟨g^n,Subgroup.zpow_mem_zpowers _ _⟩ : G))
    intro m n e
    simpa only [height] using congrArg (fun a : G => displacement a.val x) e
  · intro a
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp a.property
    change a.val • x = x
    rw [← hn]
    exact zpow_smul_of_fixed fx n
  · apply eq_bot_iff.mpr
    intro a ha
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp a.property
    have hh := displacement_eq_zero_of_mem_identityLocus (mem_germKernel.mp ha)
    rw [← hn,height] at hh
    exact Subtype.ext (hn.symm.trans (by rw [hh,zpow_zero]; rfl))
  · intro hl
    have hh := displacement_eq_zero_of_mem_identityLocus ((localExact _ _).mpr hl)
    rw [d] at hh
    exact one_ne_zero hh

theorem allDeepTraps {g : V} {q : Cantor} (h : q ∈ sinks g) :
    ∃ L : ℕ, ∀ u : Word, L ≤ u.length → q ∈ PiNat.wordCylinder u →
      ∃ v : Word, v ≠ [] ∧ Branch g u (u ++ v) := by
  obtain ⟨a,b,hb,hq⟩ := exists_branch g q
  refine ⟨a.length,?_⟩
  intro u hu hqu
  have ha : a <+: u := by
    rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hq hqu with ha|ha
    · exact ha
    · rw [ha.eq_of_length_le hu]
  obtain ⟨s,hs⟩ := ha
  have H : Branch g u (b ++ s) := by rw [← hs]; exact hb.refine s
  have hq' := H.smul_mem hqu
  rw [h.1] at hq'
  have ht := h.2
  rw [H.displacement_eq hqu,branchChange] at ht
  have pre : u <+: b ++ s := by
    rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hqu hq' with p|p
    · exact p
    · have := p.length_le
      omega
  obtain ⟨v,hv⟩ := pre
  refine ⟨v,?_,hv ▸ H⟩
  intro he
  rw [← hv,he,List.append_nil] at ht
  omega

theorem closedSupportWreath {X : Type} [TopologicalSpace X] {s t : X ≃ₜ X} (hs : s ≠ 1)
    (hw : ∀ i j : ℤ, i ≠ j →
      Disjoint (t^i • closure {x : X | s x ≠ x}) (t^j • closure {x : X | s x ≠ x})) :
    Nonempty (StandardRestrictedWreathProduct (Subgroup.zpowers s) (Multiplicative ℤ) ≃*
      Subgroup.closure ({s,t} : Set (X ≃ₜ X))) ∧ ¬ IsOfFinOrder t ∧
    (IsOfFinOrder s → Nonempty (Lamplighter (orderOf s) ≃*
      Subgroup.closure ({s,t} : Set (X ≃ₜ X)))) := by
  have h : SupportedIn s (closure {x : X | s x ≠ x}) := by
    intro x hx
    by_contra hn
    exact hx (subset_closure hn)
  exact ⟨wandering_cyclic_subgroup_iso h hs hw,wandering_shift_infinite h hs hw,
    wandering_finite_cyclic_iso h hs hw⟩

theorem grammarExact (D : List Entry) (o : Output D.length) (h : solve D = some o)
    (w : List (Letter D.length)) :
    Relation.ReflTransGen o.cfg.Produces [Symbol.nonterminal o.cfg.initial]
      (w.map Symbol.terminal) ↔ (w.map fun l =>
      if l.2 = true then (D.get l.1).value else (D.get l.1).value⁻¹).prod = 1 :=
  (output D o h).2.2.2.2.1 w

end OtherAudit
