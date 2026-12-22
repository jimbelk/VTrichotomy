import FReal.Shared.SphereBottleneck
import PaperLib.Combinatorics.GraphMinor.PlanarAccessCut

/-! M8d. Uniform end separation and the invariant nested cut system.
The uncrossing stage below is adapted from the private stage lemma in
PaperLib.Combinatorics.GraphMinor.PlanarAccessCut (pinned FormalPapers
4573418837ba257bb7b870b5536c64527b803642). -/
namespace SimpleGraph
open Set
universe u

variable {V : Type u}

theorem paEdgeBdy_eq_image_orientedCut (G : SimpleGraph V) (A : Set V) :
    G.paEdgeBdy A = (fun e : V × V => s(e.1,e.2)) '' ThompsonLean.orientedCut G A := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  rw [mem_edgeBoundary_pair]
  constructor
  · rintro ⟨h,hab | hba⟩
    · exact ⟨(a,b),⟨h,hab.1,hab.2⟩,rfl⟩
    · exact ⟨(b,a),⟨h.symm,hba.1,hba.2⟩,Sym2.eq_swap⟩
  · rintro ⟨⟨c,d⟩,⟨h,hc,hd⟩,he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨h,Or.inl ⟨hc,hd⟩⟩
    · exact ⟨h.symm,Or.inr ⟨hc,hd⟩⟩

theorem paEdgeBdy_orientedCut_injOn (G : SimpleGraph V) (A : Set V) :
    Set.InjOn (fun e : V × V => s(e.1,e.2)) (ThompsonLean.orientedCut G A) := by
  rintro ⟨a,b⟩ ⟨ha,haA,hbA⟩ ⟨c,d⟩ ⟨hc,hcA,hdA⟩ he
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact (hbA hcA).elim

theorem IsBond.orientedCut_data {G : SimpleGraph V} {A : Set V} (h : G.IsBond A) :
    ThompsonLean.TightSide G A ∧ (ThompsonLean.orientedCut G A).Finite ∧
        (ThompsonLean.orientedCut G A).ncard = (G.paEdgeBdy A).ncard := by
  have he := paEdgeBdy_eq_image_orientedCut G A
  have hi := paEdgeBdy_orientedCut_injOn G A
  refine ⟨⟨h.2.2.2.1.preconnected,h.2.2.2.2.preconnected⟩,?_,?_⟩
  · exact (Set.finite_image_iff hi).mp (he ▸ h.2.2.1)
  · rw [he]; symm; exact (Set.ncard_image_iff ((Set.finite_image_iff hi).mp (he ▸ h.2.2.1))).mpr hi

theorem mem_paBallFinset_iff_dist {G : SimpleGraph V} [G.LocallyFinite] [DecidableEq V]
    (hc : G.Connected) {n : ℕ} {a b : V} :
    b ∈ paBallFinset G n a ↔ G.dist a b ≤ n := by
  rw [mem_ballFinset_iff]
  constructor
  · rintro ⟨p,hp⟩
    exact (G.dist_le p).trans hp
  · intro h
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
    exact ⟨p,hp ▸ h⟩

/-- Bounded sphere-component diameters give uniformly bounded edge separators
of any two distinct ends of a vertex-transitive locally finite graph. -/
theorem exists_uniform_endSeparator_of_sphere_bottleneck {G : SimpleGraph V}
    [G.LocallyFinite] (hc : G.Connected) (r : V)
    (ht : ∀ a : V, ∃ e : G ≃g G, e a = r) (R : ℕ)
    (hR : ∀ u v : V, (hd : G.dist r u = G.dist r v) →
       (G.induce {z : V | G.dist r u ≤ G.dist r z}).Reachable
        ⟨u,by simp⟩ ⟨v,by exact hd.le⟩ → G.dist u v ≤ R) :
    ∃ k : ℕ, ∀ {ω₁ ω₂ : G.GraphEnd}, ω₁ ≠ ω₂ →
      ∃ (A : Set V) (hf : (G.paEdgeBdy A).Finite),
        endInCut G A hf ω₁ ∧ ¬ endInCut G A hf ω₂ ∧ (G.paEdgeBdy A).ncard ≤ k := by
  classical
  let B := paBallFinset G (R+1) r
  refine ⟨B.card * B.card,?_⟩
  intro ω₁ ω₂ hne
  have hne' := mt GraphEnd.eq_iff_endComponent_eq.mpr hne
  push Not at hne'
  obtain ⟨K,hK,hsep⟩ := hne'
  obtain ⟨m,hm⟩ := (hK.image (G.dist r)).bddAbove
  let W : Set V := {z | G.dist r z < m+1}
  have hKW : K ⊆ W := fun z hz => Nat.lt_succ_of_le (hm (mem_image_of_mem _ hz))
  have hW : W.Finite := (paBallFinset G m r).finite_toSet.subset
    (fun z hz => (mem_paBallFinset_iff_dist hc).mpr (Nat.le_of_lt_succ hz))
  let A : Set V := {v | v ∈ ω₁.endComponent hW}
  have hsepW : ω₁.endComponent hW ≠ ω₂.endComponent hW := by
    have hhom (ω : G.GraphEnd) : (ω.endComponent hW).hom hKW = ω.endComponent hK := by
      induction ω using GraphEnd.ind with | h p =>
      obtain ⟨N,hN⟩ := p.eventually_mem_endComponent hW
      obtain ⟨M,hM⟩ := p.eventually_mem_endComponent hK
      have h1 := hN (max N M) (le_max_left _ _)
      have h2 := hM (max N M) (le_max_right _ _)
      exact ((ComponentCompl.subset_hom _ hKW h1).2).symm.trans h2.2
    intro he
    exact hsep ((hhom ω₁).symm.trans ((congrArg (fun C : G.ComponentCompl W => C.hom hKW) he).trans (hhom ω₂)))
  have hcros : ∀ {a b : V}, (a,b) ∈ ThompsonLean.orientedCut G A →
      G.dist r a = m+1 := by
    intro a b hab
    have ha := hab.2.1
    have hb : b ∈ W := by
      by_contra hb
      exact hab.2.2 ⟨hb,(G.componentComplMk_eq_of_adj hb ha.1 hab.1.symm).trans ha.2⟩
    have hda : m+1 ≤ G.dist r a := Nat.le_of_not_gt ha.1
    have hdb : G.dist r b < m+1 := hb
    have hdist : G.dist r a ≤ G.dist r b + G.dist b a := hc.dist_triangle
    have hadj := dist_eq_one_iff_adj.mpr (show G.Adj b a from hab.1.symm)
    omega
  have hdiam : ∀ {a b c d : V}, (a,b) ∈ ThompsonLean.orientedCut G A →
        (c,d) ∈ ThompsonLean.orientedCut G A → G.dist a c ≤ R := by
    intro a b c d hab hcd
    have hd := (hcros hab).trans (hcros hcd).symm
    apply hR a c hd
    have ha := hab.2.1
    have hh := hcd.2.1
    -- equal components in the complement of the ball
    have hreach := ConnectedComponent.exact (ha.2.trans hh.2.symm)
    have hsets : Wᶜ = {z : V | G.dist r a ≤ G.dist r z} := by
      ext z
      simp only [W,mem_compl_iff,mem_ofPred_eq,not_lt,hcros hab]
    exact hreach.map (SimpleGraph.induceHom SimpleGraph.Hom.id (show Wᶜ ⊆ {z : V | G.dist r a ≤ G.dist r z} from hsets.le))
  have hfcard : (ThompsonLean.orientedCut G A).Finite ∧
      (ThompsonLean.orientedCut G A).ncard ≤ B.card * B.card := by
    by_cases hn : (ThompsonLean.orientedCut G A).Nonempty
    · obtain ⟨⟨a,b⟩,hab⟩ := hn
      obtain ⟨e,he⟩ := ht a
      let f : V × V → V × V := fun p => (e p.1,e p.2)
      have hi : Function.Injective f := fun p q h =>
        Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
      have hs : ThompsonLean.orientedCut G A ⊆ f ⁻¹' (↑(B ×ˢ B) : Set (V × V)) := by
        rintro ⟨c,d⟩ hcd
        have h1 := hdiam hab hcd
        have h2 : G.dist a d ≤ G.dist a c + G.dist c d := hc.dist_triangle
        have h3 := dist_eq_one_iff_adj.mpr (show G.Adj c d from hcd.1)
        change (e c,e d) ∈ B ×ˢ B
        rw [Finset.mem_product]
        constructor <;> apply (mem_paBallFinset_iff_dist hc).mpr <;> rw [← he,e.dist_eq] <;> omega
      exact ⟨((B ×ˢ B).finite_toSet.preimage hi.injOn).subset hs,
        (Set.ncard_le_ncard_of_injOn f (show Set.MapsTo f (ThompsonLean.orientedCut G A) (↑(B ×ˢ B) : Set (V × V)) from fun _ hx => hs hx) hi.injOn (B ×ˢ B).finite_toSet).trans
          (by simp)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hn
      simp [hn]
  have he := paEdgeBdy_eq_image_orientedCut G A
  have hf : (G.paEdgeBdy A).Finite := he.symm ▸ hfcard.1.image _
  refine ⟨A,hf,?_,?_,?_⟩
  · induction ω₁ using GraphEnd.ind with | h p =>
    exact p.eventually_mem_endComponent hW
  · induction ω₂ using GraphEnd.ind with | h q =>
    rintro ⟨N,hN⟩
    obtain ⟨M,hM⟩ := q.eventually_mem_endComponent hW
    exact hsepW ((hN (max N M) (le_max_left _ _)).2.symm.trans
      (hM (max N M) (le_max_right _ _)).2)
  · rw [he,(Set.ncard_image_iff hfcard.1).mpr (paEdgeBdy_orientedCut_injOn G A)]
    exact hfcard.2


/-- Uniform radius property for every crossing edge of a bond. -/
def UniformBondRadius (G : SimpleGraph V) (k D : ℕ) : Prop :=
  ∀ A : Set V, G.IsBond A → (G.paEdgeBdy A).ncard ≤ k →
    ∀ a b : V, (a,b) ∈ ThompsonLean.orientedCut G A →
      ∀ z ∈ ThompsonLean.cutBoundary G A, G.dist a z ≤ D

theorem exists_uniform_bondRadius {G : SimpleGraph V} [G.LocallyFinite] (r : V)
    (ht : ∀ a : V, ∃ e : G ≃g G, e a = r) (k : ℕ) :
    ∃ D, UniformBondRadius G k D := by
  obtain ⟨D,hD⟩ := ThompsonLean.exists_uniform_tightCut_radius r
    (Set.toFinite (G.neighborSet r)) ht k
  refine ⟨D,?_⟩
  intro A hA hk a b hab z hz
  obtain ⟨hT,hf,he⟩ := hA.orientedCut_data
  exact hD A ⟨hT,hf,he.trans_le hk⟩ a b hab z hz

/-- Radius-version of PaperLib's three-branch witness lemma.
The argument through hsplit and the final reduction are adapted from
emptyVertex_exists_three_branch_witness in PlanarAccessCut.lean. -/
theorem m8_emptyVertex_three_branch_witness {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableEq V] (hconn : G.Connected) {L k : ℕ} (hrad : UniformBondRadius G k L)
    (S : NestedCuts V) (hbond : ∀ A ∈ S.cuts, G.IsBond A)
    (hcard : ∀ A ∈ S.cuts, (G.paEdgeBdy A).ncard ≤ k)
    (O : S.TreeVertex) (hemp : ∀ u : V, O ≠ S.principalVertex u) :
    ∃ v : V, ∃ A₁ A₂ A₃ : Set V,
      A₁ ∈ S.minimalCuts O ∧ A₂ ∈ S.minimalCuts O ∧ A₃ ∈ S.minimalCuts O ∧
      A₁ ≠ A₂ ∧ A₁ ≠ A₃ ∧ A₂ ≠ A₃ ∧
      (∃ u ∈ paBallFinset G L v, u ∈ A₁ᶜ) ∧
      (∃ u ∈ paBallFinset G L v, u ∈ A₂ᶜ) ∧
      (∃ u ∈ paBallFinset G L v, u ∈ A₃ᶜ) := by
  classical
  let _ : Nonempty V := hconn.nonempty
  have hpart := (S.emptyVertex_minimal_partition hemp).1
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨A, ⟨hAM, hv₀Ac⟩, _⟩ := hpart v₀
  have hA_bond : G.IsBond A := hbond A (O.sub hAM.1)
  obtain ⟨e₁, he₁⟩ := paEdgeBdy_nonempty_of_conn hconn hA_bond.2.1
    (by simpa [compl_compl] using hA_bond.1)
  rw [paEdgeBdy_compl] at he₁
  obtain ⟨h1adj_e, x₁, y₁, he₁Eq, hx₁A, hy₁Ac⟩ := he₁
  have h1adj : G.Adj x₁ y₁ := by rw [he₁Eq] at h1adj_e; exact h1adj_e
  obtain ⟨B, ⟨hBM, hx₁Bc⟩, _⟩ := hpart x₁
  have hBA : B ≠ A := fun hEq ↦ hx₁Bc (hEq ▸ hx₁A)
  have hABc_ne : (Aᶜ ∪ Bᶜ)ᶜ.Nonempty := by
    by_contra hemp_c
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp_c
    have hdisjAB : Disjoint Aᶜ Bᶜ := S.disjoint_compl_of_mem_minimalCuts hAM hBM hBA.symm
    have hEqBAc : B = Aᶜ := by
      ext z
      constructor
      · intro hzB hzA
        have : z ∈ Aᶜ ∪ Bᶜ := hemp_c.symm ▸ Set.mem_univ z
        rcases this with h | h
        · exact h hzA
        · exact h hzB
      · intro hzAc
        exact Classical.not_not.mp (Set.disjoint_left.mp hdisjAB hzAc)
    exact O.not_mem_compl hAM.1 (hEqBAc ▸ hBM.1)
  obtain ⟨e₂, he₂⟩ := paEdgeBdy_nonempty_of_conn hconn ⟨v₀, Or.inl hv₀Ac⟩ hABc_ne
  obtain ⟨h2adj_e, z₂, w₂, he₂Eq, hz₂AB, hw₂not⟩ := he₂
  have hw₂_adj : G.Adj z₂ w₂ := by rw [he₂Eq] at h2adj_e; exact h2adj_e
  have hsplit : ∀ {P Q : Set V}, P ∈ S.minimalCuts O → Q ∈ S.minimalCuts O → P ≠ Q →
      (∃ u ∈ Pᶜ, ∃ w ∈ Qᶜ, G.Adj u w) →
      (∃ u ∈ Pᶜ, ∃ w ∈ P, w ∉ Qᶜ ∧ G.Adj u w) →
      ∃ v : V, ∃ A₁ A₂ A₃ : Set V,
        A₁ ∈ S.minimalCuts O ∧ A₂ ∈ S.minimalCuts O ∧ A₃ ∈ S.minimalCuts O ∧
        A₁ ≠ A₂ ∧ A₁ ≠ A₃ ∧ A₂ ≠ A₃ ∧
        (∃ u ∈ paBallFinset G L v, u ∈ A₁ᶜ) ∧
        (∃ u ∈ paBallFinset G L v, u ∈ A₂ᶜ) ∧
        (∃ u ∈ paBallFinset G L v, u ∈ A₃ᶜ) := by
    intro P Q hPM hQM hPQ ⟨u₁, hu₁Pc, w₁, hw₁Qc, h1a⟩ ⟨u₂, hu₂Pc, w₂', hw₂'P, hw₂'notQ, h2a⟩
    have hP_bond : G.IsBond P := hbond P (O.sub hPM.1)
    have hw₁P : w₁ ∈ P :=
      Classical.not_not.mp
        (Set.disjoint_right.mp (S.disjoint_compl_of_mem_minimalCuts hPM hQM hPQ) hw₁Qc)
    have hcut₁ : (w₁,u₁) ∈ ThompsonLean.orientedCut G P := ⟨h1a.symm,hw₁P,hu₁Pc⟩
    have hcut₂ : (w₂',u₂) ∈ ThompsonLean.orientedCut G P := ⟨h2a.symm,hw₂'P,hu₂Pc⟩
    obtain ⟨R,⟨hRM,hw₂Rc⟩,_⟩ := hpart w₂'
    have hRP : R ≠ P := fun hEq => hw₂Rc (hEq ▸ hw₂'P)
    have hRQ : R ≠ Q := fun hEq => hw₂'notQ (hEq ▸ hw₂Rc)
    have hu := hrad P hP_bond (hcard P (O.sub hPM.1)) w₁ u₁ hcut₁ u₁
      (Or.inr ⟨(w₁,u₁),hcut₁,rfl⟩)
    have hw := hrad P hP_bond (hcard P (O.sub hPM.1)) w₁ u₁ hcut₁ w₂'
      (Or.inl ⟨(w₂',u₂),hcut₂,rfl⟩)
    exact ⟨w₁,P,Q,R,hPM,hQM,hRM,hPQ,hRP.symm,hRQ.symm,
      ⟨u₁,(mem_paBallFinset_iff_dist hconn).mpr hu,hu₁Pc⟩,
      ⟨w₁,(mem_paBallFinset_iff_dist hconn).mpr (by simp),hw₁Qc⟩,
      ⟨w₂',(mem_paBallFinset_iff_dist hconn).mpr hw,hw₂Rc⟩⟩
  have hw₂_notA : w₂ ∉ Aᶜ := fun h ↦ hw₂not (Or.inl h)
  have hw₂_notB : w₂ ∉ Bᶜ := fun h ↦ hw₂not (Or.inr h)
  have hw₂A : w₂ ∈ A := by simpa using hw₂_notA
  have hw₂B : w₂ ∈ B := by simpa using hw₂_notB
  rcases hz₂AB with hz₂Ac | hz₂Bc
  · exact hsplit hAM hBM hBA.symm ⟨y₁, hy₁Ac, x₁, hx₁Bc, h1adj.symm⟩
      ⟨z₂, hz₂Ac, w₂, hw₂A, hw₂_notB, hw₂_adj⟩
  · exact hsplit hBM hAM hBA ⟨x₁, hx₁Bc, y₁, hy₁Ac, h1adj⟩
      ⟨z₂, hz₂Bc, w₂, hw₂B, hw₂_notA, hw₂_adj⟩


/-- A good intermediate nested cut set of `r` unoriented `Γ`-orbits of minimal end-separating bonds
with bounded boundary size. -/
private def M8GoodCutStage (G : SimpleGraph V) (Γ : Type u) [Group Γ] [MulAction Γ V]
    (S : NestedCuts V) (r : ℕ) : Prop :=
  (∀ A ∈ S.cuts, G.IsBond A) ∧
  (∀ A ∈ S.cuts, G.IsMinEndSeparator A) ∧
  (∃ K : ℕ, ∀ A ∈ S.cuts, (G.paEdgeBdy A).ncard ≤ K) ∧
  ∃ hinv : (∀ (g : Γ) {A : Set V}, A ∈ S.cuts → (g • ·) '' A ∈ S.cuts),
    @Finite (@MulAction.orbitRel.Quotient Γ S.UnorientedCut _ (S.unorientedAction hinv)) ∧
    @Nat.card (@MulAction.orbitRel.Quotient Γ S.UnorientedCut _ (S.unorientedAction hinv)) = r

/-- **Two-stage uncrossing step**: given a good nested cut stage `S` with `r` orbits and two
distinct ends not yet separated by `S`, there exists a good nested cut stage `S'` with `r + 1`
orbits. -/
private theorem m8_next_goodCutStage {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    {Γ : Type u} [Group Γ] [MulAction Γ V] [G.IsIsometricAction Γ]
    {S : NestedCuts V} {r : ℕ} (hS : M8GoodCutStage G Γ S r)
    (hunsep : ∃ ω₁ ω₂ : G.GraphEnd, ω₁ ≠ ω₂ ∧
      ∀ (C : Set V) (hC : C ∈ S.cuts),
        endInCut G C (hS.1 C hC).2.2.1 ω₁ ↔ endInCut G C (hS.1 C hC).2.2.1 ω₂) :
    ∃ S' : NestedCuts V, M8GoodCutStage G Γ S' (r + 1) := by
  classical
  obtain ⟨hbond, hminSep, ⟨K₀, hK₀⟩, hinv, hfin_orb, hcard_orb⟩ := hS
  let Unsep (ω₁ ω₂ : G.GraphEnd) : Prop :=
    ∀ (C : Set V) (hC : C ∈ S.cuts),
      endInCut G C (hbond C hC).2.2.1 ω₁ ↔ endInCut G C (hbond C hC).2.2.1 ω₂
  have hUnsep_smul : ∀ (g : Γ) {ω₁ ω₂ : G.GraphEnd}, Unsep ω₁ ω₂ →
      Unsep (endSmul g ω₁) (endSmul g ω₂) := by
    intro g ω₁ ω₂ hu C hC
    let C' := (g⁻¹ • ·) '' C
    have hC' : C' ∈ S.cuts := hinv g⁻¹ hC
    have hEq : (g • ·) '' C' = C := by ext x; simp [C', Set.mem_image]
    have h1 := endInCut_smul g (hbond C' hC').2.2.1 ω₁
    have h2 := endInCut_smul g (hbond C' hC').2.2.1 ω₂
    have hiff := hu C' hC'
    have hcast : ∀ ω,
        endInCut G ((g • ·) '' C') (paEdgeBdy_finite_smul g (hbond C' hC').2.2.1) ω ↔
          endInCut G C (hbond C hC).2.2.1 ω := fun ω ↦ by
      induction ω using GraphEnd.ind with | h r' => simp only [endInCut_toEnd, hEq]
    rw [← hcast, ← hcast, h1, h2]
    exact hiff
  let SepSet : Set (Set V) :=
    {A : Set V | ∃ (hfin : (G.paEdgeBdy A).Finite) (ω₁ ω₂ : G.GraphEnd),
      Unsep ω₁ ω₂ ∧ endInCut G A hfin ω₁ ∧ ¬ endInCut G A hfin ω₂}
  have hSep_ne : SepSet.Nonempty := by
    obtain ⟨ω₁, ω₂, hne, hu⟩ := hunsep
    obtain ⟨A, hfin, h1, h2⟩ := exists_finite_edgeBoundary_separating_ends hne
    exact ⟨A, hfin, ω₁, ω₂, hu, h1, h2⟩
  let sizes : Set ℕ := {n : ℕ | ∃ A ∈ SepSet, (G.paEdgeBdy A).ncard = n}
  have hsizes_ne : sizes.Nonempty := by
    obtain ⟨A, hA⟩ := hSep_ne; exact ⟨(G.paEdgeBdy A).ncard, A, hA, rfl⟩
  let k : ℕ := Nat.find hsizes_ne
  have hk_spec : k ∈ sizes := Nat.find_spec hsizes_ne
  have hk_min : ∀ A ∈ SepSet, k ≤ (G.paEdgeBdy A).ncard := fun A hA ↦
    Nat.find_min' hsizes_ne ⟨A, hA, rfl⟩
  let M : Set (Set V) := {A ∈ SepSet | (G.paEdgeBdy A).ncard = k}
  have hM_ne : M.Nonempty := by obtain ⟨A, hA, hcard⟩ := hk_spec; exact ⟨A, hA, hcard⟩
  have hM_compl : ∀ {A : Set V}, A ∈ M → Aᶜ ∈ M := by
    rintro A ⟨⟨hfin, ω₁, ω₂, hu, h1, h2⟩, hcard⟩
    have hfinc : (G.paEdgeBdy Aᶜ).Finite := by rw [paEdgeBdy_compl]; exact hfin
    refine ⟨⟨hfinc, ω₂, ω₁, fun C hC ↦ (hu C hC).symm,
      (endInCut_compl hfin ω₂).mpr h2, fun hc ↦ ((endInCut_compl hfin ω₁).mp hc) h1⟩,
      by simpa [paEdgeBdy_compl] using hcard⟩
  have hM_smul : ∀ (g : Γ) {A : Set V}, A ∈ M → (g • ·) '' A ∈ M := by
    rintro g A ⟨⟨hfin, ω₁, ω₂, hu, h1, h2⟩, hcard⟩
    refine ⟨⟨paEdgeBdy_finite_smul g hfin, endSmul g ω₁, endSmul g ω₂,
      hUnsep_smul g hu, (endInCut_smul g hfin ω₁).mpr h1,
      fun hc ↦ h2 ((endInCut_smul g hfin ω₂).mp hc)⟩,
      by rw [paEdgeBdy_ncard_smul, hcard]⟩
  have hM_minSep : ∀ {A : Set V}, A ∈ M → G.IsMinEndSeparator A := by
    rintro A ⟨⟨hfin, ω₁, ω₂, hu, h1, h2⟩, hcard⟩
    exact ⟨hfin, ω₁, ω₂, h1, h2,
      fun D hD hD1 hD2 ↦ hcard ▸ hk_min D ⟨hD, ω₁, ω₂, hu, hD1, hD2⟩⟩
  have hM_bond : ∀ {A : Set V}, A ∈ M → G.IsBond A := fun hA ↦ (hM_minSep hA).isBond hconn
  have hν_fin : ∀ A ∈ M, {E ∈ S.cuts | PaCutCross A E}.Finite := fun A hA ↦
    (finite_bonds_crossing hconn (hM_bond hA) K₀).subset
      (fun E ⟨hES, hcr⟩ ↦ ⟨hbond E hES, hK₀ E hES, hcr⟩)
  let ν (A : Set V) : ℕ := {E ∈ S.cuts | PaCutCross A E}.ncard
  let νSet : Set ℕ := {n : ℕ | ∃ A ∈ M, ν A = n}
  have hνSet_ne : νSet.Nonempty := by obtain ⟨A, hA⟩ := hM_ne; exact ⟨ν A, A, hA, rfl⟩
  let ν₀ : ℕ := Nat.find hνSet_ne
  obtain ⟨A₀, hA₀M, hA₀ν⟩ := Nat.find_spec hνSet_ne
  have hν₀_zero : ν₀ = 0 := by
    by_contra hpos
    have hνA₀_pos : 0 < ν A₀ := by
      have hEq : ν A₀ = ν₀ := hA₀ν
      omega
    have hcr_ne : {E ∈ S.cuts | PaCutCross A₀ E}.Nonempty :=
      (Set.ncard_pos (hν_fin A₀ hA₀M)).mp hνA₀_pos
    obtain ⟨E₀, hE₀S, hcr₀⟩ := hcr_ne
    have hA₀M_copy := hA₀M
    obtain ⟨⟨hA₀fin, ω₁, ω₂, hu, h1, h2⟩, hA₀card⟩ := hA₀M_copy
    have hE_choose : ∃ (E : Set V) (hES : E ∈ S.cuts), PaCutCross A₀ E ∧
        endInCut G E (hbond E hES).2.2.1 ω₁ ∧ endInCut G E (hbond E hES).2.2.1 ω₂ := by
      by_cases hωE : endInCut G E₀ (hbond E₀ hE₀S).2.2.1 ω₁
      · exact ⟨E₀, hE₀S, hcr₀, hωE, (hu E₀ hE₀S).mp hωE⟩
      · have hE₀cS : E₀ᶜ ∈ S.cuts := S.compl_mem E₀ hE₀S
        have h1c : endInCut G E₀ᶜ (hbond E₀ᶜ hE₀cS).2.2.1 ω₁ :=
          (endInCut_compl (hbond E₀ hE₀S).2.2.1 ω₁).mpr hωE
        exact ⟨E₀ᶜ, hE₀cS, (cutCrosses_compl_right A₀ E₀).mpr hcr₀, h1c,
          (hu E₀ᶜ hE₀cS).mp h1c⟩
    obtain ⟨E, hES, hcrE, hω₁E, hω₂E⟩ := hE_choose
    have hEfin : (G.paEdgeBdy E).Finite := (hbond E hES).2.2.1
    obtain ⟨hEfin', η₁, η₂, hη₁E, hη₂E, hEmin⟩ := hminSep E hES
    have hdrop : ∀ {X : Set V} (hXM : X ∈ M) {α₁ α₂ : G.GraphEnd},
        Unsep α₁ α₂ → endInCut G E hEfin α₁ → endInCut G E hEfin α₂ →
        PaCutCross X E →
        endInCut G X (hM_bond hXM).2.2.1 α₁ → ¬ endInCut G X (hM_bond hXM).2.2.1 α₂ →
        (¬ endInCut G X (hM_bond hXM).2.2.1 η₂) →
        X ∩ E ∈ M ∧ ν (X ∩ E) < ν X := by
      intro X hXM α₁ α₂ huα hα₁E _ hcrXE hX1 hX2 hXη₂
      have hXfin : (G.paEdgeBdy X).Finite := (hM_bond hXM).2.2.1
      obtain ⟨hXE_fin, hXUE_fin, hsubm⟩ := paEdgeBdy_submodular hXfin hEfin
      have hXE_sep : X ∩ E ∈ SepSet := ⟨hXE_fin, α₁, α₂, huα,
        (endInCut_inter hXfin hEfin hXE_fin α₁).mpr ⟨hX1, hα₁E⟩,
        fun hc ↦ hX2 ((endInCut_inter hXfin hEfin hXE_fin α₂).mp hc).1⟩
      have hXE_ge : k ≤ (G.paEdgeBdy (X ∩ E)).ncard := hk_min _ hXE_sep
      have hXUE_ge : (G.paEdgeBdy E).ncard ≤ (G.paEdgeBdy (X ∪ E)).ncard :=
        hEmin (X ∪ E) hXUE_fin
          ((endInCut_union hXfin hEfin hXUE_fin η₁).mpr (Or.inr hη₁E))
          (fun hc ↦ ((endInCut_union hXfin hEfin hXUE_fin η₂).mp hc).elim hXη₂ hη₂E)
      have hXE_M : X ∩ E ∈ M := ⟨hXE_sep, by have := hXM.2; omega⟩
      have hss : {F ∈ S.cuts | PaCutCross (X ∩ E) F} ⊂ {F ∈ S.cuts | PaCutCross X F} := by
        refine ⟨fun F ⟨hFS, hcrF⟩ ↦ ⟨hFS,
          cutCrosses_of_cutCrosses_inter_of_nested hcrXE (S.nested F hFS E hES) hcrF⟩, ?_⟩
        intro hle
        have hcr_self : PaCutCross (X ∩ E) E := (hle ⟨hES, hcrXE⟩).2
        obtain ⟨x, hxXE, hxEc⟩ := hcr_self.2.1
        exact hxEc hxXE.2
      exact ⟨hXE_M, Set.ncard_lt_ncard hss (hν_fin X hXM)⟩
    by_cases hη₂A₀ : endInCut G A₀ hA₀fin η₂
    · have hA₀cM : A₀ᶜ ∈ M := hM_compl hA₀M
      have hν_eq : ν A₀ᶜ = ν A₀ := congrArg Set.ncard
        (by ext F; exact and_congr_right fun _ ↦ paCutCross_compl_l A₀ F)
      have hXη₂ : ¬ endInCut G A₀ᶜ (hM_bond hA₀cM).2.2.1 η₂ := fun hc ↦
        ((endInCut_compl hA₀fin η₂).mp hc) hη₂A₀
      obtain ⟨hXE_M, hlt⟩ := hdrop hA₀cM (fun C hC ↦ (hu C hC).symm) hω₂E hω₁E
        ((paCutCross_compl_l A₀ E).mpr hcrE)
        ((endInCut_compl hA₀fin ω₂).mpr h2)
        (fun hc ↦ ((endInCut_compl hA₀fin ω₁).mp hc) h1) hXη₂
      have hmin_ν : ν₀ ≤ ν (A₀ᶜ ∩ E) := Nat.find_min' hνSet_ne ⟨A₀ᶜ ∩ E, hXE_M, rfl⟩
      have hEq : ν A₀ = ν₀ := hA₀ν
      omega
    · obtain ⟨hXE_M, hlt⟩ := hdrop hA₀M hu hω₁E hω₂E hcrE h1 h2 hη₂A₀
      have hmin_ν : ν₀ ≤ ν (A₀ ∩ E) := Nat.find_min' hνSet_ne ⟨A₀ ∩ E, hXE_M, rfl⟩
      have hEq : ν A₀ = ν₀ := hA₀ν
      omega
  let N : Set (Set V) := {A ∈ M | ∀ E ∈ S.cuts, ¬ PaCutCross A E}
  have hN_ne : N.Nonempty := by
    refine ⟨A₀, hA₀M, fun E hES hcr ↦ ?_⟩
    have hpos : 0 < ν A₀ := (Set.ncard_pos (hν_fin A₀ hA₀M)).mpr ⟨E, hES, hcr⟩
    have hEq : ν A₀ = ν₀ := hA₀ν
    omega
  have hN_compl : ∀ {A : Set V}, A ∈ N → Aᶜ ∈ N := fun {A} ⟨hAM, hnest⟩ ↦
    ⟨hM_compl hAM, fun E hES hcr ↦ hnest E hES ((paCutCross_compl_l A E).mp hcr)⟩
  have hN_smul : ∀ (g : Γ) {A : Set V}, A ∈ N → (g • ·) '' A ∈ N := fun g {A} ⟨hAM, hnest⟩ ↦ by
    refine ⟨hM_smul g hAM, fun E hES hcr ↦ ?_⟩
    let E' := (g⁻¹ • ·) '' E
    have hE'S : E' ∈ S.cuts := hinv g⁻¹ hES
    have hcr' : PaCutCross A E' := by
      have hsm := (cutCrosses_image_iff g⁻¹ ((g • ·) '' A) E).mpr hcr
      have hEqA : (g⁻¹ • ·) '' ((g • ·) '' A) = A := by ext x; simp [Set.mem_image]
      rwa [hEqA] at hsm
    exact hnest E' hE'S hcr'
  have hμ_fin : ∀ A ∈ N, {B ∈ N | PaCutCross A B}.Finite := fun A hA ↦
    (finite_bonds_crossing hconn (hM_bond hA.1) k).subset
      (fun B ⟨hBN, hcr⟩ ↦ ⟨hM_bond hBN.1, hBN.1.2.le, hcr⟩)
  let μ (A : Set V) : ℕ := {B ∈ N | PaCutCross A B}.ncard
  let μSet : Set ℕ := {n : ℕ | ∃ A ∈ N, μ A = n}
  have hμSet_ne : μSet.Nonempty := by obtain ⟨A, hA⟩ := hN_ne; exact ⟨μ A, A, hA, rfl⟩
  let m : ℕ := Nat.find hμSet_ne
  obtain ⟨A, hAN, hAμ⟩ := Nat.find_spec hμSet_ne
  have hm_min : ∀ B ∈ N, m ≤ μ B := fun B hB ↦ Nat.find_min' hμSet_ne ⟨B, hB, rfl⟩
  let Nstar : Set (Set V) := {B ∈ N | μ B = m}
  have hA_star : A ∈ Nstar := ⟨hAN, hAμ⟩
  have hμ_compl : ∀ B : Set V, μ Bᶜ = μ B := fun B ↦
    congrArg Set.ncard (by ext C; exact and_congr_right fun _ ↦ paCutCross_compl_l B C)
  have hμ_smul : ∀ (g : Γ) (B : Set V), μ ((g • ·) '' B) = μ B := fun g B ↦ by
    have hEq : {C ∈ N | PaCutCross ((g • ·) '' B) C} =
        ((g • ·) '' ·) '' {C ∈ N | PaCutCross B C} := by
      ext C
      constructor
      · rintro ⟨hCN, hcr⟩
        let C' := (g⁻¹ • ·) '' C
        refine ⟨C', ⟨hN_smul g⁻¹ hCN, ?_⟩, by ext x; simp [C', Set.mem_image]⟩
        have hsm := (cutCrosses_image_iff g⁻¹ ((g • ·) '' B) C).mpr hcr
        have hEqB : (g⁻¹ • ·) '' ((g • ·) '' B) = B := by ext x; simp [Set.mem_image]
        rwa [hEqB] at hsm
      · rintro ⟨C', ⟨hC'N, hcr⟩, rfl⟩
        exact ⟨hN_smul g hC'N, (cutCrosses_image_iff g B C').mpr hcr⟩
    rw [show μ ((g • ·) '' B) = {C ∈ N | PaCutCross ((g • ·) '' B) C}.ncard from rfl, hEq]
    have hinj : Function.Injective (fun C : Set V ↦ (g • ·) '' C) := fun C₁ C₂ h ↦ by
      ext x
      have := Set.ext_iff.mp h (g • x)
      simp only [Set.mem_image, (MulAction.injective g).eq_iff, exists_eq_right] at this
      exact this
    exact Set.ncard_image_of_injective _ hinj
  have hNstar_nested : ∀ B₁ ∈ Nstar, ∀ B₂ ∈ Nstar, ¬ PaCutCross B₁ B₂ := by
    intro B₁ hB₁ B₂ hB₂ hcr
    have hcontra_opp : ∀ {X Y : Set V} (hXN : X ∈ N) (hYN : Y ∈ N),
        μ X = m → μ Y = m → PaCutCross X Y →
        X ∩ Y ∈ SepSet → Xᶜ ∩ Yᶜ ∈ SepSet → False := by
      intro X Y hXN hYN hXμ hYμ hcrXY h1sep h2sep
      have hXfin : (G.paEdgeBdy X).Finite := (hM_bond hXN.1).2.2.1
      have hYfin : (G.paEdgeBdy Y).Finite := (hM_bond hYN.1).2.2.1
      obtain ⟨hXY_fin, hXUY_fin, hsubm⟩ := paEdgeBdy_submodular hXfin hYfin
      have h1ge : k ≤ (G.paEdgeBdy (X ∩ Y)).ncard := hk_min _ h1sep
      have h2ge : k ≤ (G.paEdgeBdy (Xᶜ ∩ Yᶜ)).ncard := hk_min _ h2sep
      have hEq_compl : Xᶜ ∩ Yᶜ = (X ∪ Y)ᶜ := (Set.compl_union X Y).symm
      have h2ge' : k ≤ (G.paEdgeBdy (X ∪ Y)).ncard := by
        rwa [hEq_compl, paEdgeBdy_compl] at h2ge
      have hXcard := hXN.1.2
      have hYcard := hYN.1.2
      have h1M : X ∩ Y ∈ M := ⟨h1sep, by omega⟩
      have h2M : Xᶜ ∩ Yᶜ ∈ M := ⟨h2sep, by rw [hEq_compl, paEdgeBdy_compl]; omega⟩
      have h1N : X ∩ Y ∈ N := ⟨h1M, fun E hES ↦
        (not_cutCrosses_inter_of_not_cross hcrXY (hXN.2 E hES) (hYN.2 E hES)).1⟩
      have h2N : Xᶜ ∩ Yᶜ ∈ N := ⟨h2M, fun E hES ↦
        (not_cutCrosses_inter_of_not_cross hcrXY (hXN.2 E hES) (hYN.2 E hES)).2⟩
      have hlt := ncard_cross_opposite_corners_lt (ℱ := N) (fun _ h ↦ hN_compl h)
        hXN hYN hcrXY (hμ_fin X hXN) (hμ_fin Y hYN) (hμ_fin (X ∩ Y) h1N) (hμ_fin (Xᶜ ∩ Yᶜ) h2N)
      have hle1 : m ≤ μ (X ∩ Y) := hm_min _ h1N
      have hle2 : m ≤ μ (Xᶜ ∩ Yᶜ) := hm_min _ h2N
      change μ (X ∩ Y) + μ (Xᶜ ∩ Yᶜ) + 4 ≤ μ X + μ Y at hlt
      omega
    obtain ⟨⟨hB₁fin, ω₁, ω₂, hu₁, hω₁, hω₂⟩, _⟩ := hB₁.1.1
    obtain ⟨⟨hB₂fin, η₁, η₂, hu₂, hη₁, hη₂⟩, _⟩ := hB₂.1.1
    have hB₁c_fin : (G.paEdgeBdy B₁ᶜ).Finite := by rw [paEdgeBdy_compl]; exact hB₁fin
    have hB₂c_fin : (G.paEdgeBdy B₂ᶜ).Finite := by rw [paEdgeBdy_compl]; exact hB₂fin
    by_cases hω₁B₂ : endInCut G B₂ hB₂fin ω₁
    · by_cases hω₂B₂ : endInCut G B₂ hB₂fin ω₂
      · by_cases hη₂B₁ : endInCut G B₁ hB₁fin η₂
        · obtain ⟨h1f, _, _⟩ := paEdgeBdy_submodular hB₁c_fin hB₂fin
          have h1sep : B₁ᶜ ∩ B₂ ∈ SepSet := ⟨h1f, ω₂, ω₁, fun C hC ↦ (hu₁ C hC).symm,
            (endInCut_inter hB₁c_fin hB₂fin h1f ω₂).mpr
              ⟨(endInCut_compl hB₁fin ω₂).mpr hω₂, hω₂B₂⟩,
            fun hc ↦ ((endInCut_compl hB₁fin ω₁).mp
              ((endInCut_inter hB₁c_fin hB₂fin h1f ω₁).mp hc).1) hω₁⟩
          have h2sep : B₁ᶜᶜ ∩ B₂ᶜ ∈ SepSet := by
            rw [compl_compl]
            obtain ⟨hif, _, _⟩ := paEdgeBdy_submodular hB₁fin hB₂c_fin
            exact ⟨hif, η₂, η₁, fun C hC ↦ (hu₂ C hC).symm,
              (endInCut_inter hB₁fin hB₂c_fin hif η₂).mpr
                ⟨hη₂B₁, (endInCut_compl hB₂fin η₂).mpr hη₂⟩,
              fun hc ↦ ((endInCut_compl hB₂fin η₁).mp
                ((endInCut_inter hB₁fin hB₂c_fin hif η₁).mp hc).2) hη₁⟩
          exact hcontra_opp (hN_compl hB₁.1) hB₂.1 (by rw [hμ_compl, hB₁.2]) hB₂.2
            ((paCutCross_compl_l B₁ B₂).mpr hcr) h1sep h2sep
        · obtain ⟨h1f, _, _⟩ := paEdgeBdy_submodular hB₁fin hB₂fin
          obtain ⟨h2f, _, _⟩ := paEdgeBdy_submodular hB₁c_fin hB₂c_fin
          have h1sep : B₁ ∩ B₂ ∈ SepSet := ⟨h1f, ω₁, ω₂, hu₁,
            (endInCut_inter hB₁fin hB₂fin h1f ω₁).mpr ⟨hω₁, hω₁B₂⟩,
            fun hc ↦ hω₂ ((endInCut_inter hB₁fin hB₂fin h1f ω₂).mp hc).1⟩
          have h2sep : B₁ᶜ ∩ B₂ᶜ ∈ SepSet := ⟨h2f, η₂, η₁, fun C hC ↦ (hu₂ C hC).symm,
            (endInCut_inter hB₁c_fin hB₂c_fin h2f η₂).mpr
              ⟨(endInCut_compl hB₁fin η₂).mpr hη₂B₁, (endInCut_compl hB₂fin η₂).mpr hη₂⟩,
            fun hc ↦ ((endInCut_compl hB₂fin η₁).mp
              ((endInCut_inter hB₁c_fin hB₂c_fin h2f η₁).mp hc).2) hη₁⟩
          exact hcontra_opp hB₁.1 hB₂.1 hB₁.2 hB₂.2 hcr h1sep h2sep
      · obtain ⟨h1f, _, _⟩ := paEdgeBdy_submodular hB₁fin hB₂fin
        obtain ⟨h2f, _, _⟩ := paEdgeBdy_submodular hB₁c_fin hB₂c_fin
        have h1sep : B₁ ∩ B₂ ∈ SepSet := ⟨h1f, ω₁, ω₂, hu₁,
          (endInCut_inter hB₁fin hB₂fin h1f ω₁).mpr ⟨hω₁, hω₁B₂⟩,
          fun hc ↦ hω₂ ((endInCut_inter hB₁fin hB₂fin h1f ω₂).mp hc).1⟩
        have h2sep : B₁ᶜ ∩ B₂ᶜ ∈ SepSet := ⟨h2f, ω₂, ω₁, fun C hC ↦ (hu₁ C hC).symm,
          (endInCut_inter hB₁c_fin hB₂c_fin h2f ω₂).mpr
            ⟨(endInCut_compl hB₁fin ω₂).mpr hω₂, (endInCut_compl hB₂fin ω₂).mpr hω₂B₂⟩,
          fun hc ↦ ((endInCut_compl hB₁fin ω₁).mp
            ((endInCut_inter hB₁c_fin hB₂c_fin h2f ω₁).mp hc).1) hω₁⟩
        exact hcontra_opp hB₁.1 hB₂.1 hB₁.2 hB₂.2 hcr h1sep h2sep
    · by_cases hω₂B₂ : endInCut G B₂ hB₂fin ω₂
      · obtain ⟨h1f, _, _⟩ := paEdgeBdy_submodular hB₁fin hB₂c_fin
        obtain ⟨h2f, _, _⟩ := paEdgeBdy_submodular hB₁c_fin hB₂fin
        have h1sep : B₁ ∩ B₂ᶜ ∈ SepSet := ⟨h1f, ω₁, ω₂, hu₁,
          (endInCut_inter hB₁fin hB₂c_fin h1f ω₁).mpr ⟨hω₁, (endInCut_compl hB₂fin ω₁).mpr hω₁B₂⟩,
          fun hc ↦ hω₂ ((endInCut_inter hB₁fin hB₂c_fin h1f ω₂).mp hc).1⟩
        have h2sep : B₁ᶜ ∩ B₂ᶜᶜ ∈ SepSet := by
          rw [compl_compl]
          exact ⟨h2f, ω₂, ω₁, fun C hC ↦ (hu₁ C hC).symm,
            (endInCut_inter hB₁c_fin hB₂fin h2f ω₂).mpr
              ⟨(endInCut_compl hB₁fin ω₂).mpr hω₂, hω₂B₂⟩,
            fun hc ↦ ((endInCut_compl hB₁fin ω₁).mp
              ((endInCut_inter hB₁c_fin hB₂fin h2f ω₁).mp hc).1) hω₁⟩
        exact hcontra_opp hB₁.1 (hN_compl hB₂.1) hB₁.2 (by rw [hμ_compl, hB₂.2])
          ((cutCrosses_compl_right B₁ B₂).mpr hcr) h1sep h2sep
      · by_cases hη₁B₁ : endInCut G B₁ hB₁fin η₁
        · obtain ⟨h1f, _, _⟩ := paEdgeBdy_submodular hB₁c_fin hB₂c_fin
          obtain ⟨h2f, _, _⟩ := paEdgeBdy_submodular hB₁fin hB₂fin
          have h1sep : B₁ᶜ ∩ B₂ᶜ ∈ SepSet := ⟨h1f, ω₂, ω₁, fun C hC ↦ (hu₁ C hC).symm,
            (endInCut_inter hB₁c_fin hB₂c_fin h1f ω₂).mpr
              ⟨(endInCut_compl hB₁fin ω₂).mpr hω₂, (endInCut_compl hB₂fin ω₂).mpr hω₂B₂⟩,
            fun hc ↦ ((endInCut_compl hB₁fin ω₁).mp
              ((endInCut_inter hB₁c_fin hB₂c_fin h1f ω₁).mp hc).1) hω₁⟩
          have h2sep : B₁ᶜᶜ ∩ B₂ᶜᶜ ∈ SepSet := by
            rw [compl_compl, compl_compl]
            exact ⟨h2f, η₁, η₂, hu₂,
              (endInCut_inter hB₁fin hB₂fin h2f η₁).mpr ⟨hη₁B₁, hη₁⟩,
              fun hc ↦ hη₂ ((endInCut_inter hB₁fin hB₂fin h2f η₂).mp hc).2⟩
          exact hcontra_opp (hN_compl hB₁.1) (hN_compl hB₂.1)
            (by rw [hμ_compl, hB₁.2]) (by rw [hμ_compl, hB₂.2])
            ((cutCrosses_compl_right B₁ᶜ B₂).mpr ((paCutCross_compl_l B₁ B₂).mpr hcr))
            h1sep h2sep
        · obtain ⟨h1f, _, _⟩ := paEdgeBdy_submodular hB₁fin hB₂c_fin
          obtain ⟨h2f, _, _⟩ := paEdgeBdy_submodular hB₁c_fin hB₂fin
          have h1sep : B₁ ∩ B₂ᶜ ∈ SepSet := ⟨h1f, ω₁, ω₂, hu₁,
            (endInCut_inter hB₁fin hB₂c_fin h1f ω₁).mpr
              ⟨hω₁, (endInCut_compl hB₂fin ω₁).mpr hω₁B₂⟩,
            fun hc ↦ hω₂ ((endInCut_inter hB₁fin hB₂c_fin h1f ω₂).mp hc).1⟩
          have h2sep : B₁ᶜ ∩ B₂ᶜᶜ ∈ SepSet := by
            rw [compl_compl]
            exact ⟨h2f, η₁, η₂, hu₂,
              (endInCut_inter hB₁c_fin hB₂fin h2f η₁).mpr
                ⟨(endInCut_compl hB₁fin η₁).mpr hη₁B₁, hη₁⟩,
              fun hc ↦ hη₂ ((endInCut_inter hB₁c_fin hB₂fin h2f η₂).mp hc).2⟩
          exact hcontra_opp hB₁.1 (hN_compl hB₂.1) hB₁.2 (by rw [hμ_compl, hB₂.2])
            ((cutCrosses_compl_right B₁ B₂).mpr hcr) h1sep h2sep
  let orbA : Set (Set V) := {C : Set V | ∃ g : Γ, C = (g • ·) '' A ∨ C = (g • ·) '' Aᶜ}
  have horbA_sub : orbA ⊆ Nstar := by
    rintro C ⟨g, rfl | rfl⟩
    · exact ⟨hN_smul g hA_star.1, by rw [hμ_smul, hA_star.2]⟩
    · exact ⟨hN_smul g (hN_compl hA_star.1), by rw [hμ_smul, hμ_compl, hA_star.2]⟩
  have hA_notS : A ∉ S.cuts := by
    intro hAS
    obtain ⟨⟨_, ω₁, ω₂, hu, h1, h2⟩, _⟩ := hAN.1
    exact h2 ((hu A hAS).mp h1)
  have horbA_disj : Disjoint orbA S.cuts := by
    rw [Set.disjoint_left]
    rintro C ⟨g, rfl | rfl⟩ hCS
    · have h1 : (g⁻¹ • ·) '' ((g • ·) '' A) ∈ S.cuts := hinv g⁻¹ hCS
      have hEq : (g⁻¹ • ·) '' ((g • ·) '' A) = A := by ext x; simp [Set.mem_image]
      exact hA_notS (hEq ▸ h1)
    · have h1 : (g⁻¹ • ·) '' ((g • ·) '' Aᶜ) ∈ S.cuts := hinv g⁻¹ hCS
      have hEq : (g⁻¹ • ·) '' ((g • ·) '' Aᶜ) = Aᶜ := by ext x; simp [Set.mem_image]
      exact hA_notS (compl_compl A ▸ S.compl_mem Aᶜ (hEq ▸ h1))
  have hS'_bond : ∀ C ∈ S.cuts ∪ orbA, G.IsBond C := by
    rintro C (hC | hC)
    · exact hbond C hC
    · exact hM_bond (horbA_sub hC).1.1
  have hS'_card : ∀ C ∈ S.cuts ∪ orbA, (G.paEdgeBdy C).ncard ≤ max K₀ k := by
    rintro C (hC | hC)
    · exact (hK₀ C hC).trans (le_max_left _ _)
    · exact (horbA_sub hC).1.1.2.le.trans (le_max_right _ _)
  let S' : NestedCuts V :=
    { cuts := S.cuts ∪ orbA
      proper := fun C hC ↦ ⟨(hS'_bond C hC).1, (hS'_bond C hC).2.1⟩
      compl_mem := by
        rintro C (hC | ⟨g, rfl | rfl⟩)
        · exact Or.inl (S.compl_mem C hC)
        · exact Or.inr ⟨g, Or.inr (image_smul_compl g A)⟩
        · exact Or.inr ⟨g, Or.inl (by rw [image_smul_compl, compl_compl])⟩
      nested := by
        rintro C₁ (h1 | h1) C₂ (h2 | h2)
        · exact S.nested C₁ h1 C₂ h2
        · exact fun hcr ↦ (horbA_sub h2).1.2 C₁ h1 hcr.symm
        · exact (horbA_sub h1).1.2 C₂ h2
        · exact hNstar_nested C₁ (horbA_sub h1) C₂ (horbA_sub h2)
      sep_finite := fun x y ↦
        (finite_bonds_separating_vertices hconn x y (max K₀ k)).subset
          (fun C ⟨hC, hx, hy⟩ ↦ ⟨hS'_bond C hC, hx, hy, hS'_card C hC⟩) }
  have hinv' : ∀ (g : Γ) {C : Set V}, C ∈ S'.cuts → (g • ·) '' C ∈ S'.cuts := by
    rintro g C (hC | ⟨h, rfl | rfl⟩)
    · exact Or.inl (hinv g hC)
    · refine Or.inr ⟨g * h, Or.inl ?_⟩; ext x; simp [mul_smul, Set.mem_image]
    · refine Or.inr ⟨g * h, Or.inr ?_⟩; ext x; simp [mul_smul, Set.mem_image]
  let _ : MulAction Γ S.UnorientedCut := S.unorientedAction hinv
  let _ : MulAction Γ S'.UnorientedCut := S'.unorientedAction hinv'
  let emb : S.UnorientedCut → S'.UnorientedCut :=
    Quotient.map (fun C : S.cuts ↦ (⟨C.1, Or.inl C.2⟩ : S'.cuts)) (fun _ _ h ↦ h)
  have hemb_inj : Function.Injective emb := by
    intro q₁ q₂ hEq
    induction q₁ using Quotient.inductionOn with | _ C₁ =>
    induction q₂ using Quotient.inductionOn with | _ C₂ =>
    change Quotient.mk S'.unorientedSetoid ⟨C₁.1, Or.inl C₁.2⟩ =
      Quotient.mk S'.unorientedSetoid ⟨C₂.1, Or.inl C₂.2⟩ at hEq
    exact Quotient.sound (s := S.unorientedSetoid)
      (Quotient.exact (s := S'.unorientedSetoid) hEq)
  have hemb_smul : ∀ (g : Γ) (q : S.UnorientedCut), emb (g • q) = g • emb q := by
    intro g q
    induction q using Quotient.inductionOn with | _ C => rfl
  let rS : Setoid S.UnorientedCut := MulAction.orbitRel Γ S.UnorientedCut
  let rS' : Setoid S'.UnorientedCut := MulAction.orbitRel Γ S'.UnorientedCut
  let uA : S'.UnorientedCut :=
    Quotient.mk S'.unorientedSetoid ⟨A, Or.inr ⟨1, Or.inl (by ext x; simp)⟩⟩
  let qA : Quotient rS' := Quotient.mk rS' uA
  let toOrb : Option (Quotient rS) → Quotient rS'
    | none => qA
    | some q => Quotient.map (sa := rS) (sb := rS') emb (fun a b hab ↦ by
        obtain ⟨g, hg⟩ := hab
        exact ⟨g, by dsimp only at hg; change g • emb b = emb a; rw [← hemb_smul, hg]⟩) q
  have hdisj_orbit : ∀ {C : Set V} (_ : C ∈ S.cuts) (g : Γ),
      (g • ·) '' C ≠ A ∧ (g • ·) '' C ≠ Aᶜ := by
    intro C hCS g
    have hpull : ∀ {B : Set V}, (g • ·) '' C = B → C = (g⁻¹ • ·) '' B := fun h ↦ by
      ext x
      simp only [Set.mem_image]
      constructor
      · intro hx; exact ⟨g • x, h ▸ ⟨x, hx, rfl⟩, inv_smul_smul g x⟩
      · rintro ⟨y, hyB, rfl⟩
        rw [← h] at hyB; obtain ⟨z, hz, hEq⟩ := hyB
        rw [← hEq, inv_smul_smul]; exact hz
    exact ⟨fun h ↦ Set.disjoint_left.mp horbA_disj ⟨g⁻¹, Or.inl (hpull h)⟩ hCS,
      fun h ↦ Set.disjoint_left.mp horbA_disj ⟨g⁻¹, Or.inr (hpull h)⟩ hCS⟩
  have htoOrb_bij : Function.Bijective toOrb := by
    constructor
    · rintro (_ | q₁) (_ | q₂) hEq
      · rfl
      · exfalso
        induction q₂ using Quotient.inductionOn with | _ u₂ =>
        induction u₂ using Quotient.inductionOn with | _ C₂ =>
        have hEq' : Quotient.mk rS' uA =
            Quotient.mk rS' (Quotient.mk S'.unorientedSetoid ⟨C₂.1, Or.inl C₂.2⟩) := hEq
        obtain ⟨g, hg⟩ := Quotient.exact (s := rS') hEq'
        have hg' : Quotient.mk S'.unorientedSetoid ⟨(g • ·) '' C₂.1, _⟩ = uA := hg
        rcases Quotient.exact (s := S'.unorientedSetoid) hg' with h | h
        · exact (hdisj_orbit C₂.2 g).1 h
        · exact (hdisj_orbit C₂.2 g).2 h
      · exfalso
        induction q₁ using Quotient.inductionOn with | _ u₁ =>
        induction u₁ using Quotient.inductionOn with | _ C₁ =>
        have hEq' : Quotient.mk rS' uA =
            Quotient.mk rS' (Quotient.mk S'.unorientedSetoid ⟨C₁.1, Or.inl C₁.2⟩) := hEq.symm
        obtain ⟨g, hg⟩ := Quotient.exact (s := rS') hEq'
        have hg' : Quotient.mk S'.unorientedSetoid ⟨(g • ·) '' C₁.1, _⟩ = uA := hg
        rcases Quotient.exact (s := S'.unorientedSetoid) hg' with h | h
        · exact (hdisj_orbit C₁.2 g).1 h
        · exact (hdisj_orbit C₁.2 g).2 h
      · congr 1
        induction q₁ using Quotient.inductionOn with | _ u₁ =>
        induction q₂ using Quotient.inductionOn with | _ u₂ =>
        have hEq' : Quotient.mk rS' (emb u₁) = Quotient.mk rS' (emb u₂) := hEq
        obtain ⟨g, hg⟩ := Quotient.exact (s := rS') hEq'
        change g • emb u₂ = emb u₁ at hg
        exact Quotient.sound (s := rS) ⟨g, hemb_inj (by rw [hemb_smul]; exact hg)⟩
    · intro q'
      induction q' using Quotient.inductionOn with | _ u' =>
      induction u' using Quotient.inductionOn with | _ C' =>
      rcases C'.2 with hCS | ⟨g, hEq | hEq⟩
      · exact ⟨some (Quotient.mk rS (Quotient.mk S.unorientedSetoid ⟨C'.1, hCS⟩)), rfl⟩
      · refine ⟨none, Quotient.sound (s := rS') ⟨g⁻¹, ?_⟩⟩
        change Quotient.mk S'.unorientedSetoid ⟨(g⁻¹ • ·) '' C'.1, _⟩ = uA
        apply Quotient.sound (s := S'.unorientedSetoid); left
        change (g⁻¹ • ·) '' C'.1 = A
        rw [hEq]; ext x; simp [Set.mem_image]
      · refine ⟨none, Quotient.sound (s := rS') ⟨g⁻¹, ?_⟩⟩
        change Quotient.mk S'.unorientedSetoid ⟨(g⁻¹ • ·) '' C'.1, _⟩ = uA
        apply Quotient.sound (s := S'.unorientedSetoid); right
        change (g⁻¹ • ·) '' C'.1 = Aᶜ
        rw [hEq]; ext x; simp [Set.mem_image]
  let eOrb := Equiv.ofBijective toOrb htoOrb_bij
  have hfin' : @Finite (@MulAction.orbitRel.Quotient Γ S'.UnorientedCut _
      (S'.unorientedAction hinv')) := Finite.of_equiv _ eOrb
  let _ : Fintype (@MulAction.orbitRel.Quotient Γ S.UnorientedCut _ (S.unorientedAction hinv)) :=
    Fintype.ofFinite _
  have hcard' : @Nat.card (@MulAction.orbitRel.Quotient Γ S'.UnorientedCut _
      (S'.unorientedAction hinv')) = r + 1 := by
    rw [← Nat.card_congr eOrb, Nat.card_eq_fintype_card, Fintype.card_option]
    have hprev : Fintype.card (Quotient rS) = r := by
      rw [← Nat.card_eq_fintype_card]; exact hcard_orb
    omega
  refine ⟨S', hS'_bond, ?_, ⟨max K₀ k, hS'_card⟩, hinv', hfin', hcard'⟩
  rintro C (hC | hC)
  · exact hminSep C hC
  · exact hM_minSep (horbA_sub hC).1.1

theorem exists_nested_endSeparating_of_uniform_endSeparator {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (Γ : Type u) [Group Γ] [MulAction Γ V]
    (hqt : G.IsQuasiTransitiveAction Γ) {k L : ℕ} (hrad : UniformBondRadius G k L)
    (hsep : ∀ {ω₁ ω₂ : G.GraphEnd}, ω₁ ≠ ω₂ →
      ∃ (A : Set V) (hf : (G.paEdgeBdy A).Finite),
        endInCut G A hf ω₁ ∧ ¬ endInCut G A hf ω₂ ∧ (G.paEdgeBdy A).ncard ≤ k) :
    ∃ (S : NestedCuts V) (hbond : ∀ A ∈ S.cuts, G.IsBond A)
      (hinv : ∀ (g : Γ) {A : Set V}, A ∈ S.cuts → (g • ·) '' A ∈ S.cuts),
        @Finite (@MulAction.orbitRel.Quotient Γ S.UnorientedCut _ (S.unorientedAction hinv)) ∧
        (∀ A ∈ S.cuts, (G.paEdgeBdy A).ncard ≤ k) ∧
        (∀ ω₁ ω₂ : G.GraphEnd, ω₁ ≠ ω₂ → ∃ A, ∃ hA : A ∈ S.cuts,
          ¬ (endInCut G A (hbond A hA).2.2.1 ω₁ ↔ endInCut G A (hbond A hA).2.2.1 ω₂)) := by
  classical
  let _ : Nonempty V := hconn.nonempty
  let _ : Finite (MulAction.orbitRel.Quotient Γ V) := hqt.1
  let _ : G.IsIsometricAction Γ := hqt.2
  let _ : Finite (EdgeOrbits G Γ) := finite_edgeOrbits_of_locallyFinite
  by_contra hnotAcc
  let Bmax : ℕ := masterCutOrbitBound G Γ (paBallFinset G L)
  have hstage : ∀ r : ℕ, ∃ S : NestedCuts V, M8GoodCutStage G Γ S r := by
    intro r
    induction r with
    | zero =>
      let S₀ : NestedCuts V :=
        { cuts := ∅
          proper := fun _ h ↦ h.elim
          compl_mem := fun _ h ↦ h.elim
          nested := fun _ h ↦ h.elim
          sep_finite := fun _ _ ↦ Set.finite_empty.subset (fun _ h ↦ h.1) }
      have hinv₀ : ∀ (g : Γ) {A : Set V}, A ∈ S₀.cuts → (g • ·) '' A ∈ S₀.cuts :=
        fun _ _ h ↦ h.elim
      have hemp_unor : IsEmpty S₀.UnorientedCut :=
        ⟨fun q ↦ Quotient.inductionOn q fun A ↦ A.2.elim⟩
      have hemp_orb : IsEmpty (@MulAction.orbitRel.Quotient Γ S₀.UnorientedCut _
          (S₀.unorientedAction hinv₀)) :=
        ⟨fun q ↦ Quotient.inductionOn q fun u ↦ hemp_unor.false u⟩
      let _ : Fintype (@MulAction.orbitRel.Quotient Γ S₀.UnorientedCut _
          (S₀.unorientedAction hinv₀)) := Fintype.ofIsEmpty
      exact ⟨S₀, fun _ h ↦ h.elim, fun _ h ↦ h.elim, ⟨0, fun _ h ↦ h.elim⟩,
        hinv₀, inferInstance, Nat.card_eq_fintype_card.trans Fintype.card_eq_zero⟩
    | succ r ih =>
      obtain ⟨S, hS⟩ := ih
      have hunsep : ∃ ω₁ ω₂ : G.GraphEnd, ω₁ ≠ ω₂ ∧
          ∀ (C : Set V) (hC : C ∈ S.cuts),
            endInCut G C (hS.1 C hC).2.2.1 ω₁ ↔ endInCut G C (hS.1 C hC).2.2.1 ω₂ := by
        by_contra hall
        push Not at hall
        apply hnotAcc
        obtain ⟨hb,hm,_,hinv,hfin,hcard⟩ := hS
        refine ⟨S,hb,hinv,hfin,?_,?_⟩
        · intro A hA
          obtain ⟨hf,ω₁,ω₂,h1,h2,hmin⟩ := hm A hA
          have hne : ω₁ ≠ ω₂ := fun h => h2 (h ▸ h1)
          obtain ⟨B,hB,hB1,hB2,hBk⟩ := hsep hne
          exact (hmin B hB hB1 hB2).trans hBk
        · intro ω₁ ω₂ hne
          obtain ⟨C,hC,hCdiff⟩ := hall ω₁ ω₂ hne
          exact ⟨C,hC,by tauto⟩
      exact m8_next_goodCutStage hconn hS hunsep
  obtain ⟨S, hbond, hmin, _, hinv, hfin_orb, hcard_orb⟩ := hstage (Bmax + 1)
  have hle := NestedCuts.card_unorientedCut_orbits_le (H := G) (X := V) (Γ := Γ) hconn
    (paBallFinset G L) (mem_ballFinset_smul_iff L) S hinv hfin_orb
    (m8_emptyVertex_three_branch_witness hconn hrad S hbond (by
      intro A hA
      obtain ⟨hf,ω₁,ω₂,h1,h2,hm⟩ := hmin A hA
      obtain ⟨B,hB,hB1,hB2,hBk⟩ := hsep (show ω₁ ≠ ω₂ from fun h => h2 (h ▸ h1))
      exact (hm B hB hB1 hB2).trans hBk))
  change @Nat.card (@MulAction.orbitRel.Quotient Γ S.UnorientedCut _
    (S.unorientedAction hinv)) ≤ Bmax at hle
  omega


end SimpleGraph
