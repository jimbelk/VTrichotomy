import FReal.Shared.TightCuts

/-! M8c. Extract tight cuts from arbitrary finite vertex separators.
The argument controls the number of components by the oriented boundary. -/
namespace ThompsonLean
open Set SimpleGraph
open scoped BigOperators

def componentSide {A : Type*} (Q : SimpleGraph A) (W : Set A)
    (C : (Q.induce W).ConnectedComponent) : Set A :=
  Subtype.val '' C.supp

theorem componentSide_subset {A : Type*} {Q : SimpleGraph A} {W : Set A}
    (C : (Q.induce W).ConnectedComponent) : componentSide Q W C ⊆ W := by
  rintro a ⟨z,_,rfl⟩
  exact z.property

theorem componentSide_nonempty {A : Type*} {Q : SimpleGraph A} {W : Set A}
    (C : (Q.induce W).ConnectedComponent) : (componentSide Q W C).Nonempty :=
  C.nonempty_supp.image _

theorem componentSide_preconnected {A : Type*} {Q : SimpleGraph A} {W : Set A}
    (C : (Q.induce W).ConnectedComponent) : (Q.induce (componentSide Q W C)).Preconnected := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  obtain ⟨a',ha',rfl⟩ := ha
  obtain ⟨b',hb',rfl⟩ := hb
  obtain ⟨p⟩ := C.reachable_of_mem_supp ha' hb'
  have hs : ∀ z ∈ p.support, z ∈ C.supp := by
    intro z hz
    rw [ConnectedComponent.mem_supp_iff] at ha' ⊢
    exact (ConnectedComponent.sound (p.reachable_of_mem_support p.start_mem_support hz)).symm.trans ha'
  let j : (Q.induce W).induce C.supp →g Q.induce (componentSide Q W C) :=
    ⟨fun z => ⟨z.val.val,⟨z.val,z.property,rfl⟩⟩,fun h => h⟩
  exact ⟨(p.induce _ hs).map j⟩

theorem componentSide_of_adj {A : Type*} {Q : SimpleGraph A} {W : Set A}
    {C : (Q.induce W).ConnectedComponent} {a b : A} (ha : a ∈ componentSide Q W C)
    (hb : b ∈ W) (he : Q.Adj a b) : b ∈ componentSide Q W C := by
  obtain ⟨z,hz,rfl⟩ := ha
  exact ⟨⟨b,hb⟩,C.mem_supp_of_adj_mem_supp hz he,rfl⟩

/-- Every component of the complement of a nonempty vertex set has a
crossing edge to that set in a connected graph. -/
theorem componentSide_exists_crossing {A : Type*} {Q : SimpleGraph A}
    (hQ : Q.Connected) {W : Set A} (hW : W.Nonempty)
    (C : (Q.induce Wᶜ).ConnectedComponent) :
    ∃ a b : A, a ∈ componentSide Q Wᶜ C ∧ b ∈ W ∧ Q.Adj a b := by
  classical
  obtain ⟨a,ha⟩ := componentSide_nonempty C
  obtain ⟨b,hb⟩ := hW
  obtain ⟨p⟩ := hQ a b
  have H {u v : A} (p : Q.Walk u v) (hu : u ∈ componentSide Q Wᶜ C) (hv : v ∈ W) :
      ∃ a b : A, a ∈ componentSide Q Wᶜ C ∧ b ∈ W ∧ Q.Adj a b := by
    induction p with
    | nil => exact False.elim ((componentSide_subset C hu) hv)
    | @cons u z v he p ih =>
      by_cases hz : z ∈ W
      · exact ⟨u,z,hu,hz,he⟩
      · exact ih (componentSide_of_adj hu hz he) hv
  exact H p ha hb

/-- With bounded boundary, the complement has at most that many
components. No bound on the size of the set itself is required. -/
theorem componentCount_le_boundary {A : Type*} {Q : SimpleGraph A}
    (hQ : Q.Connected) {W : Set A} (hW : W.Nonempty)
    (hf : (orientedCut Q W).Finite) :
    Finite (Q.induce Wᶜ).ConnectedComponent ∧
      Nat.card (Q.induce Wᶜ).ConnectedComponent ≤ (orientedCut Q W).ncard := by
  classical
  choose a b ha hb he using componentSide_exists_crossing hQ hW
  let j : (Q.induce Wᶜ).ConnectedComponent → orientedCut Q W :=
    fun C => ⟨(b C,a C),he C |>.symm,hb C,componentSide_subset C (ha C)⟩
  have hj : Function.Injective j := by
    intro C D h
    have hh : a C = a D := congrArg (fun z : orientedCut Q W => z.val.2) h
    obtain ⟨c,hc,hc'⟩ := ha C
    obtain ⟨d,hd,hd'⟩ := ha D
    have hz : c = d := Subtype.ext (hc'.trans (hh.trans hd'.symm))
    exact hc.symm.trans (hz ▸ hd)
  let _ := hf.to_subtype
  exact ⟨Finite.of_injective j hj,Nat.card_le_card_of_injective j hj⟩

/-- If a connected nonempty set is deleted, every individual component
of its complement is a tight side: attach all the other components to
the original connected set. -/
theorem tightSide_component_complement {A : Type*} {Q : SimpleGraph A}
    (hQ : Q.Connected) {W : Set A} (hW : W.Nonempty) (hconn : (Q.induce W).Preconnected)
    (C : (Q.induce Wᶜ).ConnectedComponent) :
    TightSide Q (componentSide Q Wᶜ C) := by
  classical
  let U := componentSide Q Wᶜ C
  have hdisj : W ⊆ Uᶜ := fun a ha hu => (componentSide_subset C hu) ha
  obtain ⟨r,hr⟩ := hW
  let r' : (Uᶜ : Set A) := ⟨r,hdisj hr⟩
  let j : Q.induce W →g Q.induce Uᶜ :=
    ⟨fun z => ⟨z.val,hdisj z.property⟩,fun h => h⟩
  have hrw (a : W) : (Q.induce Uᶜ).Reachable (j a) r' := by
    obtain ⟨p⟩ := hconn a ⟨r,hr⟩
    exact ⟨p.map j⟩
  have hreach (a : (Uᶜ : Set A)) : (Q.induce Uᶜ).Reachable a r' := by
    by_cases ha : a.val ∈ W
    · exact hrw ⟨a.val,ha⟩
    · let D := (Q.induce Wᶜ).connectedComponentMk ⟨a.val,ha⟩
      have haD : a.val ∈ componentSide Q Wᶜ D := ⟨⟨a.val,ha⟩,rfl,rfl⟩
      have hDC : D ≠ C := by
        intro h
        apply a.property
        change a.val ∈ componentSide Q Wᶜ C
        rw [← h]
        exact haD
      have hd : componentSide Q Wᶜ D ⊆ Uᶜ := by
        intro z hz hzc
        obtain ⟨d,hd,hd'⟩ := hz
        obtain ⟨c,hc,hc'⟩ := hzc
        have hdc : d = c := Subtype.ext (hd'.trans hc'.symm)
        exact hDC (hd.symm.trans (hdc ▸ hc))
      obtain ⟨b,c,hb,hc,he⟩ := componentSide_exists_crossing hQ ⟨r,hr⟩ D
      let i : Q.induce (componentSide Q Wᶜ D) →g Q.induce Uᶜ :=
        ⟨fun z => ⟨z.val,hd z.property⟩,fun h => h⟩
      obtain ⟨p⟩ := componentSide_preconnected D ⟨a.val,haD⟩ ⟨b,hb⟩
      have hp : (Q.induce Uᶜ).Reachable a ⟨b,hd hb⟩ := ⟨p.map i⟩
      exact hp.trans ((show (Q.induce Uᶜ).Adj ⟨b,hd hb⟩ (j ⟨c,hc⟩) from he).reachable.trans
        (hrw ⟨c,hc⟩))
  exact ⟨componentSide_preconnected C,fun a b => (hreach a).trans (hreach b).symm⟩

/-- All edges from a component of the complement meet the deleted set. -/
theorem orientedCut_component_subset {A : Type*} {Q : SimpleGraph A}
    {W : Set A} (C : (Q.induce Wᶜ).ConnectedComponent) :
    orientedCut Q (componentSide Q Wᶜ C) ⊆
      (fun e : A × A => (e.2,e.1)) ⁻¹' orientedCut Q W := by
  rintro ⟨a,b⟩ ⟨he,ha,hb⟩
  have hbw : b ∈ W := by
    by_contra hn
    exact hb (componentSide_of_adj ha hn he)
  exact ⟨he.symm,hbw,componentSide_subset C ha⟩

theorem orientedCut_component_bound {A : Type*} {Q : SimpleGraph A}
    {W : Set A} (C : (Q.induce Wᶜ).ConnectedComponent) (h : (orientedCut Q W).Finite) :
    (orientedCut Q (componentSide Q Wᶜ C)).Finite ∧
      (orientedCut Q (componentSide Q Wᶜ C)).ncard ≤ (orientedCut Q W).ncard := by
  let j : A × A → A × A := fun e => (e.2,e.1)
  have hj : Function.Injective j := fun a b he =>
    Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  exact ⟨(h.preimage hj.injOn).subset (orientedCut_component_subset C),
    Set.ncard_le_ncard_of_injOn j (fun _ hz => orientedCut_component_subset C hz) hj.injOn h⟩

/-- Pigeonhole lemma for weighted components of a complement. -/
theorem exists_componentSide_many {A F : Type*} {Q : SimpleGraph A} {W : Set A}
    (hQ : Q.Connected) (hW : W.Nonempty) (hfin : (orientedCut Q W).Finite)
    {f : F → A} [Finite F] {m : ℕ}
    (hbig : (orientedCut Q W).ncard * m < ({z : F | f z ∉ W} : Set F).ncard) :
    ∃ C : (Q.induce Wᶜ).ConnectedComponent,
      m < ({z : F | f z ∈ componentSide Q Wᶜ C} : Set F).ncard := by
  classical
  let F' := {z : F // f z ∉ W}
  let j : F' → (Q.induce Wᶜ).ConnectedComponent :=
    fun z => (Q.induce Wᶜ).connectedComponentMk ⟨f z.val,z.property⟩
  have hCc := componentCount_le_boundary hQ hW hfin
  let _ := hCc.1
  by_contra! h
  have hf : FibersBounded j m := by
    intro C
    let i : {z : F' // j z = C} → {z : F // f z ∈ componentSide Q Wᶜ C} :=
      fun z => ⟨z.val.val,⟨⟨f z.val.val,z.val.property⟩,z.property,rfl⟩⟩
    have hi : Function.Injective i := fun a b he => Subtype.ext (Subtype.ext
      (show a.val.val = b.val.val from congrArg
        (fun z : {z : F // f z ∈ componentSide Q Wᶜ C} => z.val) he))
    exact ⟨Set.toFinite _,(Nat.card_le_card_of_injective i hi).trans (h C)⟩
  have hb := (finite_preimage_ncard_le hf (s := Set.univ) (Set.toFinite _)).2
  rw [preimage_univ,ncard_univ,ncard_univ] at hb
  change Nat.card F' ≤ _ at hb
  exact (not_le_of_gt hbig) (hb.trans (Nat.mul_le_mul_right m hCc.2))

/-- Finite vertex sets in a graph of uniformly bounded degree have
bounded oriented edge boundary. -/
theorem orientedCut_degree_bound {A : Type*} {Q : SimpleGraph A} [Q.LocallyFinite]
    {W : Set A} (hW : W.Finite) {d : ℕ} (hd : ∀ a, Q.degree a ≤ d) :
    (orientedCut Q W).Finite ∧ (orientedCut Q W).ncard ≤ W.ncard*d := by
  let j : orientedCut Q W → A := fun p => p.val.1
  have hf : FibersBounded j d := by
    intro a
    let i : {z : orientedCut Q W // j z = a} → Q.neighborSet a := fun z =>
      ⟨z.val.val.2,by have he := z.val.property.1; change Q.Adj a z.val.val.2
                      have hz : z.val.val.1 = a := z.property
                      exact (congrArg (fun a' => Q.Adj a' z.val.val.2) hz).mp he⟩
    have hi : Function.Injective i := by
      intro b c he
      apply Subtype.ext
      apply Subtype.ext
      refine Prod.ext (b.property.trans c.property.symm) ?_
      exact congrArg (fun z : Q.neighborSet a => z.val) he
    let _ := Finite.of_injective i hi
    refine ⟨Set.toFinite _,(Nat.card_le_card_of_injective i hi).trans ?_⟩
    change (Q.neighborSet a).ncard ≤ d
    rw [ncard_neighborSet]
    exact hd a
  have hpre := finite_preimage_ncard_le hf hW
  have he : j ⁻¹' W = univ := by ext a; exact ⟨fun _ => trivial,fun _ => a.property.2.1⟩
  rw [he,ncard_univ] at hpre
  let _ : Finite (orientedCut Q W) := Set.finite_univ_iff.mp hpre.1
  exact ⟨Set.toFinite _,hpre.2⟩

/-- A separator balanced with respect to a finite set of marked vertices,
not necessarily all the vertices of the ambient graph. -/
theorem regularTreeMap_weighted_separator {A B F : Type*} [Fintype F]
    {Q : SimpleGraph A} {T : SimpleGraph B} (hT : T.IsTree) {f : A → B} (w : F → A)
    {k L N : ℕ} (hf : FibersBounded f k) (hwalk : EdgeWalkBound Q T f L)
    (hball : BallBound T L N) (a₀ : A) :
    ∃ S : Set A, S.Nonempty ∧ S.Finite ∧ S.ncard ≤ k*N+1 ∧
      ∀ C : (Q.induce Sᶜ).ConnectedComponent,
        2 * ({i : F | w i ∈ componentSide Q Sᶜ C} : Set F).ncard ≤ Fintype.card F := by
  classical
  obtain ⟨c,hc⟩ := exists_weighted_centroid hT (f ∘ w)
  let S := insert a₀ (f ⁻¹' T.metricBall c L)
  obtain ⟨hfin,hcard⟩ := finite_preimage_ncard_le hf (hball c).1
  have hcard' : S.ncard ≤ k*N+1 := by
    change (insert a₀ (f ⁻¹' T.metricBall c L)).ncard ≤ k*N+1
    have hh := Set.ncard_insert_le a₀ (f ⁻¹' T.metricBall c L)
    have hle := Nat.mul_le_mul_right k (hball c).2
    rw [Nat.mul_comm N k] at hle
    omega
  refine ⟨S,⟨a₀,mem_insert _ _⟩,hfin.insert _,hcard',?_⟩
  intro C
  have hej (a : (Sᶜ : Set A)) : f a.val ∉ T.metricBall c L :=
    fun h => a.property (mem_insert_of_mem _ h)
  let j : (Sᶜ : Set A) → {b : B | b ≠ c} :=
    fun a => ⟨f a.val,fun he => hej a (he ▸ T.self_mem_metricBall c L)⟩
  have hreach {a b : (Sᶜ : Set A)} (p : (Q.induce Sᶜ).Walk a b) :
      (T.induce {b : B | b ≠ c}).Reachable (j a) (j b) := by
    induction p with
    | nil => exact Reachable.rfl
    | cons h p ih => exact (reachable_outside_center hT (hej _) (hej _) (hwalk h)).trans ih
  obtain ⟨a,ha⟩ := C.nonempty_supp
  let D := (T.induce {b : B | b ≠ c}).connectedComponentMk (j a)
  have hs : {i : F | w i ∈ componentSide Q Sᶜ C} ⊆
      {i : F | (f ∘ w) i ∈ puncturedComponent T c D} := by
    rintro i ⟨b,hb,hb'⟩
    exact ⟨j b,(ConnectedComponent.sound (hreach (C.reachable_of_mem_supp ha hb).some)).symm,
      congrArg f hb'⟩
  exact (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard hs)).trans (hc D)

/-- A sufficiently large balanced marked set supplies a tight cut with
many marked vertices on each side and controlled edge boundary. -/
theorem exists_weighted_tightCut {A F : Type*} {Q : SimpleGraph A} [Fintype F]
    (hQ : Q.Connected) {W : Set A} (hW : W.Nonempty) (hf : (orientedCut Q W).Finite)
    {f : F → A} {M m : ℕ} (hM : (orientedCut Q W).ncard ≤ M)
    (hbig : M*m < ({z : F | f z ∉ W} : Set F).ncard)
    (hbig' : 2*(M*m) < Fintype.card F)
    (hbal : ∀ C : (Q.induce Wᶜ).ConnectedComponent,
      2 * ({z : F | f z ∈ componentSide Q Wᶜ C} : Set F).ncard ≤ Fintype.card F) :
    ∃ U : Set A, TightSide Q U ∧ (orientedCut Q U).Finite ∧ (orientedCut Q U).ncard ≤ M ∧
      m < ({z : F | f z ∈ U} : Set F).ncard ∧ m < ({z : F | f z ∉ U} : Set F).ncard := by
  obtain ⟨C,hC⟩ := exists_componentSide_many hQ hW hf ((Nat.mul_le_mul_right m hM).trans_lt hbig)
  let A₀ := componentSide Q Wᶜ C
  have hA := orientedCut_component_bound C hf
  have hcount := Set.ncard_add_ncard_compl {z : F | f z ∈ A₀}
  rw [Nat.card_eq_fintype_card] at hcount
  have hbalC : 2 * ({z : F | f z ∈ A₀} : Set F).ncard ≤ Fintype.card F := hbal C
  have hlt : M*m < ({z : F | f z ∉ A₀} : Set F).ncard := by
    change M*m < ({z : F | f z ∈ A₀} : Set F)ᶜ.ncard
    omega
  obtain ⟨D,hD⟩ := exists_componentSide_many hQ (componentSide_nonempty C) hA.1
    ((Nat.mul_le_mul_right m (hA.2.trans hM)).trans_lt hlt)
  let U := componentSide Q A₀ᶜ D
  have hU := orientedCut_component_bound D hA.1
  have hsub : {z : F | f z ∈ A₀} ⊆ {z : F | f z ∉ U} :=
    fun z hz hu => (componentSide_subset D hu) hz
  exact ⟨U,tightSide_component_complement hQ (componentSide_nonempty C)
    (componentSide_preconnected C) D,hU.1,hU.2.trans (hA.2.trans hM),hD,
    hC.trans_le (Set.ncard_le_ncard hsub)⟩

end ThompsonLean
