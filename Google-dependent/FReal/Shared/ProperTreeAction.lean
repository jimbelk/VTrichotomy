import FReal.Shared.StructureTreeFibres
import FReal.Shared.FiniteGraphOfGroups
import TauCeti.Combinatorics.Graph.Serre.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Serre.BarycentricSubdivision

/-! M8d: from a proper cocompact simple-tree action (possibly with
inversions) to the inversion-free Serre action on its subdivision. -/
namespace SimpleGraph
open Set TauCeti
universe u w
variable {V : Type u} {Γ : Type w} [Group Γ] [MulAction Γ V]
variable (Q : SimpleGraph V) [Q.IsIsometricAction Γ]

@[reducible] def m8DartAction : MulAction Γ Q.Dart where
  smul g d := ⟨(g • d.fst,g • d.snd),(IsIsometricAction.adj_smul_iff g).mpr d.adj⟩
  one_smul d := by apply Dart.ext; exact Prod.ext (one_smul Γ d.fst) (one_smul Γ d.snd)
  mul_smul g h d := by apply Dart.ext; exact Prod.ext (mul_smul g h d.fst) (mul_smul g h d.snd)

theorem m8SerreGraphAction :
    @SerreGraph.IsGraphAction Q.toSerreGraph Γ _ _ (m8DartAction Q) := by
  let _ : MulAction Γ Q.Dart := m8DartAction Q
  exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem finite_smul_fiber_of_finite_stabilizer (x y : V)
    [Finite (MulAction.stabilizer Γ x)] : {g : Γ | g • x = y}.Finite := by
  classical
  by_cases hn : {g : Γ | g • x = y}.Nonempty
  · obtain ⟨g₀,hg₀⟩ := hn
    let f : {g : Γ | g • x = y} → MulAction.stabilizer Γ x := fun g =>
      ⟨g₀⁻¹ * g.val,by rw [MulAction.mem_stabilizer_iff,mul_smul,g.property,← hg₀,inv_smul_smul]⟩
    let _ := Finite.of_injective f (fun a b he => Subtype.ext
      (mul_left_cancel (congrArg Subtype.val he)))
    exact Set.toFinite _
  · rw [Set.not_nonempty_iff_eq_empty] at hn
    rw [hn]; exact finite_empty

/-- Finite dart orbits and finite vertex stabilizers suffice, even when
the original action has inversions. -/
theorem virtuallyFree_of_simpleTreeAction (hT : Q.IsTree)
    [∀ x : V, Finite (MulAction.stabilizer Γ x)]
    (hfin : @Finite (@MulAction.orbitRel.Quotient Γ Q.Dart _ (m8DartAction Q))) :
    Group.IsVirtuallyFree Γ := by
  classical
  let _ : MulAction Γ Q.Dart := m8DartAction Q
  let _ : Q.toSerreGraph.IsGraphAction Γ := m8SerreGraphAction Q
  let _ : Finite (MulAction.orbitRel.Quotient Γ Q.Dart) := hfin
  let T := Q.toSerreGraph
  let B := T.barycentricSubdivision
  let ρ := SerreGraph.IsGraphAction.toAutHom T Γ
  let ρ' := SerreGraph.Aut.barycentricSubdivision.comp ρ
  let _ : MulAction Γ B.V := SerreGraph.Aut.compMulActionV ρ'
  let _ : MulAction Γ B.E := SerreGraph.Aut.compMulActionE ρ'
  let _ : B.IsGraphAction Γ := SerreGraph.Aut.isGraphAction_of_hom ρ'
  let _ : B.HasNoInversions Γ :=
    ⟨fun g e => SerreGraph.Aut.barycentricSubdivision_smul_ne_rev (ρ g) e⟩
  have hv (g : Γ) (x : V) : g • T.barycentricVertex x = T.barycentricVertex (g • x) :=
    SerreGraph.Aut.barycentricSubdivision_smul_barycentricVertex (ρ g) x
  have hm (g : Γ) (e : Q.Dart) :
      g • T.barycentricMidpoint (T.toGeomEdge e) = T.barycentricMidpoint (T.toGeomEdge (g • e)) := by
    change SerreGraph.Aut.barycentricSubdivision (ρ g) • T.barycentricMidpoint (T.toGeomEdge e) = _
    rw [SerreGraph.Aut.barycentricSubdivision_smul_barycentricMidpoint,
      SerreGraph.Aut.smul_toGeomEdge]
    rfl
  have hstab (b : B.V) : Finite (MulAction.stabilizer Γ b) := by
    induction b using SerreGraph.barycentricSubdivision_vertex_cases with
    | vertex x =>
      let f : MulAction.stabilizer Γ (T.barycentricVertex x) → MulAction.stabilizer Γ x :=
        fun g => ⟨g.val,T.barycentricVertex_injective ((hv g.val x).symm.trans g.property)⟩
      exact Finite.of_injective f (fun a b h => Subtype.ext (show a.val = b.val from congrArg (fun z => z.val) h))
    | midpoint m =>
      obtain ⟨e,rfl⟩ := T.toGeomEdge_surjective m
      have hF : ({g : Γ | g • e.fst = e.fst} ∪ {g : Γ | g • e.fst = e.snd}).Finite :=
        (finite_smul_fiber_of_finite_stabilizer e.fst e.fst).union
          (finite_smul_fiber_of_finite_stabilizer e.fst e.snd)
      let f : MulAction.stabilizer Γ (T.barycentricMidpoint (T.toGeomEdge e)) →
          ↑({g : Γ | g • e.fst = e.fst} ∪ {g : Γ | g • e.fst = e.snd}) := fun g =>
        ⟨g.val,by
          have h := T.barycentricMidpoint_injective ((hm g.val e).symm.trans g.property)
          rcases T.toGeomEdge_eq_toGeomEdge_iff.mp h.symm with h' | h'
          · exact Or.inl (congrArg (fun d : Q.Dart => d.fst) h')
          · exact Or.inr (congrArg (fun d : Q.Dart => d.fst) h')⟩
      let _ : Finite ↑({g : Γ | g • e.fst = e.fst} ∪ {g : Γ | g • e.fst = e.snd}) := hF
      exact Finite.of_injective f (fun a b h => Subtype.ext (show a.val = b.val from congrArg (fun z => z.val) h))
  let _ : ∀ b : B.V, Finite (MulAction.stabilizer Γ b) := hstab
  obtain ⟨r⟩ := hT.connected.nonempty
  let f : Option (MulAction.orbitRel.Quotient Γ Q.Dart × Bool) →
      MulAction.orbitRel.Quotient Γ B.V := fun q =>
    Quotient.mk _ (match q with
    | none => T.barycentricVertex r
    | some (q,true) => T.barycentricVertex q.out.fst
    | some (q,false) => T.barycentricMidpoint (T.toGeomEdge q.out))
  have hs : Function.Surjective f := by
    intro b
    induction b using Quotient.inductionOn with | _ b =>
    induction b using SerreGraph.barycentricSubdivision_vertex_cases with
    | midpoint m =>
      obtain ⟨e,rfl⟩ := T.toGeomEdge_surjective m
      let q : MulAction.orbitRel.Quotient Γ Q.Dart := Quotient.mk _ e
      obtain ⟨g,hg⟩ := Quotient.exact (Quotient.out_eq q)
      refine ⟨some (q,false),Quotient.sound ⟨g,?_⟩⟩
      exact (hm g e).trans (congrArg (T.barycentricMidpoint ∘ T.toGeomEdge) hg)
    | vertex x =>
      by_cases hxr : x = r
      · exact ⟨none,by subst x; rfl⟩
      obtain ⟨p⟩ := hT.connected.preconnected x r
      cases p with
      | nil => exact (hxr rfl).elim
      | cons hadj rest =>
        let e : Q.Dart := ⟨(x,_),hadj⟩
        let q : MulAction.orbitRel.Quotient Γ Q.Dart := Quotient.mk _ e
        obtain ⟨g,hg⟩ := Quotient.exact (Quotient.out_eq q)
        refine ⟨some (q,true),Quotient.sound ⟨g,?_⟩⟩
        exact (hv g x).trans (congrArg (fun d : Q.Dart => T.barycentricVertex d.fst) hg)
  let _ : Finite (B.quotientGraph Γ).V := Finite.of_surjective f hs
  exact ThompsonLean.virtuallyFree_of_treeAction
    (((SimpleGraph.isTree_toSerreGraph_iff Q).mpr hT).barycentricSubdivision)



section Nested
variable {U : Type u} {H : SimpleGraph U} {J : Type u} [Group J] [MulAction J U]
variable (S : NestedCuts U)
variable (hinv : ∀ (g : J) {A : Set U}, A ∈ S.cuts → (g • ·) '' A ∈ S.cuts)

/-- The induced action on the structure tree preserves edges.  Proof
factored from PaperLib's `NestedCuts.card_unorientedCut_orbits_le`. -/
theorem NestedCuts.m8_tree_isometric :
    @IsIsometricAction S.TreeVertex S.cutTree J _ (S.treeVertexAction hinv) := by
  let _ : MulAction J S.TreeVertex := S.treeVertexAction hinv
  refine ⟨fun g {O₁ O₂} ↦ ?_⟩
  simp only [cutTree_adj_iff]
  have hdiff_eq : (g • O₁).orient \ (g • O₂).orient =
      ((g • ·) '' ·) '' (O₁.orient \ O₂.orient) := by
    ext B
    simp only [Set.mem_sdiff, Set.mem_image]
    change (∃ A ∈ O₁.orient, (g • ·) '' A = B) ∧ ¬ (∃ A ∈ O₂.orient, (g • ·) '' A = B) ↔
      ∃ A, (A ∈ O₁.orient ∧ A ∉ O₂.orient) ∧ (g • ·) '' A = B
    constructor
    · rintro ⟨⟨A, hA1, rfl⟩, hnot⟩
      exact ⟨A, ⟨hA1, fun hA2 ↦ hnot ⟨A, hA2, rfl⟩⟩, rfl⟩
    · rintro ⟨A, ⟨hA1, hA2⟩, rfl⟩
      refine ⟨⟨A, hA1, rfl⟩, ?_⟩
      rintro ⟨C, hC2, hEq⟩
      have hCA : C = A := by
        ext x
        have := Set.ext_iff.mp hEq (g • x)
        simp only [Set.mem_image, (MulAction.injective g).eq_iff, exists_eq_right] at this
        exact this
      exact hA2 (hCA ▸ hC2)
  have hinj_img : Function.Injective (fun A : Set U ↦ (g • ·) '' A) := fun A B h ↦ by
    ext x
    have := Set.ext_iff.mp h (g • x)
    simp only [Set.mem_image, (MulAction.injective g).eq_iff, exists_eq_right] at this
    exact this
  rw [hdiff_eq, Set.ncard_image_of_injective _ hinj_img]

theorem NestedCuts.m8_edgeVertex_smul :
    letI : MulAction J S.TreeVertex := S.treeVertexAction hinv
    ∀ (g : J) (A : Set U) (hA : A ∈ S.cuts),
      S.edgeVertex ((g • ·) '' A) (hinv g hA) = g • S.edgeVertex A hA := by
  let _ : MulAction J S.TreeVertex := S.treeVertexAction hinv
  intro g A hA
  ext B
  change (B ∈ S.cuts ∧ ((g • ·) '' A ⊆ B ∨ ((g • ·) '' A)ᶜ ⊂ B)) ↔
    ∃ C ∈ (S.edgeVertex A hA).orient, (g • ·) '' C = B
  constructor
  · rintro ⟨hB, hsub | hss⟩
    · refine ⟨(g⁻¹ • ·) '' B, ⟨hinv g⁻¹ hB, Or.inl fun x hx ↦
        ⟨g • x, hsub ⟨x, hx, rfl⟩, inv_smul_smul g x⟩⟩, by ext x; simp⟩
    · refine ⟨(g⁻¹ • ·) '' B, ⟨hinv g⁻¹ hB, Or.inr ⟨fun x hx ↦
        ⟨g • x, hss.1 (by rw [image_smul_compl]; exact ⟨x, hx, rfl⟩), inv_smul_smul g x⟩,
        fun hle ↦ hss.2 fun y hy ↦ by
          rw [image_smul_compl]
          exact ⟨g⁻¹ • y, hle ⟨y, hy, rfl⟩, smul_inv_smul g y⟩⟩⟩, by ext x; simp⟩
  · rintro ⟨C, ⟨hC, hsub | hss⟩, rfl⟩
    · exact ⟨hinv g hC, Or.inl (Set.image_mono hsub)⟩
    · refine ⟨hinv g hC, Or.inr ⟨by rw [image_smul_compl]; exact Set.image_mono hss.1,
        fun hle ↦ hss.2 fun x hx ↦ ?_⟩⟩
      have hgx : g • x ∈ ((g • ·) '' A)ᶜ := hle ⟨x, hx, rfl⟩
      rw [image_smul_compl] at hgx
      obtain ⟨y, hy, hEq⟩ := hgx
      exact MulAction.injective g hEq ▸ hy

def NestedCuts.cutDart (A : S.cuts) : S.cutTree.Dart :=
  ⟨(S.edgeVertex A.val A.property,S.edgeVertex A.valᶜ (S.compl_mem _ A.property)),
    S.cutTree_adj_edgeVertex A.property⟩

theorem NestedCuts.cutDart_surjective : Function.Surjective S.cutDart := by
  intro d
  obtain ⟨A,hA⟩ := Set.ncard_eq_one.mp ((S.cutTree_adj_iff _ _).mp d.adj)
  obtain ⟨hAs,h1,h2⟩ := S.eq_edgeVertex_of_diff_eq_singleton hA
  exact ⟨⟨A,hAs⟩,by apply Dart.ext; exact Prod.ext h1.symm h2.symm⟩

theorem NestedCuts.cutDart_smul (g : J) (A : S.cuts) :
    letI : MulAction J S.TreeVertex := S.treeVertexAction hinv
    letI : S.cutTree.IsIsometricAction J := S.m8_tree_isometric hinv
    letI : MulAction J S.cutTree.Dart := m8DartAction S.cutTree
    S.cutDart ⟨(g • ·) '' A.val,hinv g A.property⟩ = g • S.cutDart A := by
  let _ : MulAction J S.TreeVertex := S.treeVertexAction hinv
  let _ : S.cutTree.IsIsometricAction J := S.m8_tree_isometric hinv
  let _ : MulAction J S.cutTree.Dart := m8DartAction S.cutTree
  apply Dart.ext
  apply Prod.ext
  · exact S.m8_edgeVertex_smul hinv g A.val A.property
  · change S.edgeVertex (((g • ·) '' A.val)ᶜ) (S.compl_mem _ (hinv g A.property)) = g • S.edgeVertex A.valᶜ (S.compl_mem _ A.property)
    rw [← S.m8_edgeVertex_smul hinv g A.valᶜ (S.compl_mem A.val A.property)]
    ext B; simp [image_smul_compl]

theorem NestedCuts.finite_dartOrbits
    (hfin : @Finite (@MulAction.orbitRel.Quotient J S.UnorientedCut _ (S.unorientedAction hinv))) :
    letI : MulAction J S.TreeVertex := S.treeVertexAction hinv
    letI : S.cutTree.IsIsometricAction J := S.m8_tree_isometric hinv
    @Finite (@MulAction.orbitRel.Quotient J S.cutTree.Dart _ (m8DartAction S.cutTree)) := by
  classical
  let _ : MulAction J S.TreeVertex := S.treeVertexAction hinv
  let _ : S.cutTree.IsIsometricAction J := S.m8_tree_isometric hinv
  let _ : MulAction J S.cutTree.Dart := m8DartAction S.cutTree
  let _ : MulAction J S.UnorientedCut := S.unorientedAction hinv
  let _ : Finite (MulAction.orbitRel.Quotient J S.UnorientedCut) := hfin
  let f : MulAction.orbitRel.Quotient J S.UnorientedCut × Bool →
      MulAction.orbitRel.Quotient J S.cutTree.Dart := fun ⟨q,b⟩ =>
    let A := q.out.out
    Quotient.mk _ (S.cutDart (if b then A else ⟨A.valᶜ,S.compl_mem _ A.property⟩))
  apply Finite.of_surjective f
  intro qd
  induction qd using Quotient.inductionOn with | _ d =>
  obtain ⟨A,rfl⟩ := S.cutDart_surjective d
  let q : MulAction.orbitRel.Quotient J S.UnorientedCut := Quotient.mk _ (S.toUnoriented A)
  obtain ⟨g,hg⟩ := Quotient.exact (Quotient.out_eq q)
  have he : S.toUnoriented ⟨(g • ·) '' A.val,hinv g A.property⟩ = S.toUnoriented q.out.out :=
    (show g • S.toUnoriented A = q.out from hg).trans (Quotient.out_eq q.out).symm
  rcases S.toUnoriented_eq_iff.mp he with h | h
  · refine ⟨(q,true),Quotient.sound ⟨g,?_⟩⟩
    change g • S.cutDart A = S.cutDart q.out.out
    rw [← S.cutDart_smul hinv]
    exact congrArg S.cutDart (Subtype.ext h)
  · refine ⟨(q,false),Quotient.sound ⟨g,?_⟩⟩
    change g • S.cutDart A = S.cutDart ⟨q.out.out.valᶜ,S.compl_mem _ q.out.out.property⟩
    rw [← S.cutDart_smul hinv]
    exact congrArg S.cutDart (Subtype.ext h)

theorem NestedCuts.finite_vertexStabilizer_of_finite_coarseFiber
    (hfree : ∀ x : U, Function.Injective (fun g : J => g • x))
    (O : S.TreeVertex) {L : ℕ} (hne : (S.coarseFiber H O L).Nonempty)
    (hfin : (S.coarseFiber H O L).Finite) [H.IsIsometricAction J] :
    @Finite (@MulAction.stabilizer J S.TreeVertex _ (S.treeVertexAction hinv) O) := by
  let _ : MulAction J S.TreeVertex := S.treeVertexAction hinv
  obtain ⟨x,hx⟩ := hne
  let f : MulAction.stabilizer J O → S.coarseFiber H O L := fun g =>
    ⟨g.val • x,by
      have hh := S.coarseFiber_smul hinv hx g.val
      change g.val • x ∈ S.coarseFiber H (g.val • O) L at hh
      rw [show g.val • O = O from g.property] at hh
      exact hh⟩
  let _ : Finite (S.coarseFiber H O L) := hfin
  exact Finite.of_injective f (fun a b he => Subtype.ext (hfree x (congrArg (fun z : S.coarseFiber H O L => z.val) he)))

end Nested
end SimpleGraph
