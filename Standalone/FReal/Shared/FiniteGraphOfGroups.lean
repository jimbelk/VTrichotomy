import PaperLib.GroupTheory.BassSerre.SubgroupTheorem
import PaperLib.GroupTheory.GeometricGroupTheory.VirtuallyFree

/-! M8d, algebraic end of the Stallings–Dunwoody route: a finite graph
of finite groups has virtually free fundamental group. This does not
assume residual finiteness. -/
namespace ThompsonLean
open TauCeti Set
universe u v w x

/-- Coset coordinates for an injectively embedded subgroup. -/
noncomputable def cosetCoordinates {E P : Type*} [Group E] [Group P]
    (f : E →* P) (hf : Function.Injective f) : (P ⧸ f.range) × E ≃ P :=
  Equiv.ofBijective (fun z => z.1.out * f z.2) (by
    constructor
    · rintro ⟨q,a⟩ ⟨r,b⟩ he
      change q.out * f a = r.out * f b at he
      have hq : q = r := by
        have h₁ : ((q.out * f a : P) : P ⧸ f.range) = q := by
          rw [← Quotient.out_eq' q]
          exact QuotientGroup.eq.mpr (by simp)
        have h₂ : ((r.out * f b : P) : P ⧸ f.range) = r := by
          rw [← Quotient.out_eq' r]
          exact QuotientGroup.eq.mpr (by simp)
        rw [← h₁,← h₂,he]
      subst r
      exact Prod.ext rfl (hf (mul_left_cancel he))
    · intro p
      let q : P ⧸ f.range := p
      have hq : ((q.out : P) : P ⧸ f.range) = p := Quotient.out_eq' q
      obtain ⟨a,ha⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp hq)
      exact ⟨(q,a),by change q.out * f a = p; rw [ha]; group⟩)

def rightRegularHom (P : Type*) [Group P] : P →* Equiv.Perm P where
  toFun g := Equiv.mulRight g⁻¹
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [Equiv.Perm.mul_apply,mul_assoc]

theorem rightRegularHom_injective (P : Type*) [Group P] :
    Function.Injective (rightRegularHom P) := by
  intro a b he
  have hh := DFunLike.congr_fun he (1 : P)
  change 1*a⁻¹ = 1*b⁻¹ at hh
  simpa using hh

/-- Two embeddings of the same group into a finite group induce
conjugate regular permutation representations on its underlying set. -/
theorem exists_regular_conjugator {E P : Type*} [Group E] [Group P] [Finite P]
    (f g : E →* P) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ t : Equiv.Perm P, ∀ e : E,
      t * rightRegularHom P (f e) * t⁻¹ = rightRegularHom P (g e) := by
  classical
  let _ := Finite.of_injective f hf
  let a := cosetCoordinates f hf
  let b := cosetCoordinates g hg
  have hcard : Nat.card (P ⧸ f.range) = Nat.card (P ⧸ g.range) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := E))
    rw [← Nat.card_prod,← Nat.card_prod,Nat.card_congr a,Nat.card_congr b]
  let c : (P ⧸ f.range) ≃ (P ⧸ g.range) :=
    (Finite.equivFin _).trans ((Equiv.cast (congrArg Fin hcard)).trans (Finite.equivFin _).symm)
  let t : Equiv.Perm P := a.symm.trans ((Equiv.prodCongr c (Equiv.refl E)).trans b)
  refine ⟨t,fun e => ?_⟩
  have hcomm : t * rightRegularHom P (f e) = rightRegularHom P (g e) * t := by
    ext x
    obtain ⟨⟨q,z⟩,rfl⟩ := a.surjective x
    have H (q : P ⧸ f.range) (z : E) : t (a (q,z)) = b (c q,z) := by simp [t]
    have h₁ : rightRegularHom P (f e) (a (q,z)) = a (q,z*e⁻¹) := by
      change (q.out*f z)*(f e)⁻¹ = q.out*f (z*e⁻¹)
      rw [map_mul,map_inv,mul_assoc]
    have h₂ : rightRegularHom P (g e) (b (c q,z)) = b (c q,z*e⁻¹) := by
      change ((c q).out*g z)*(g e)⁻¹ = (c q).out*g (z*e⁻¹)
      rw [map_mul,map_inv,mul_assoc]
    simp only [Equiv.Perm.mul_apply,h₁,H,h₂]
  rw [hcomm]
  group

/-- A finite graph of finite groups maps to a finite group injectively on
all vertex groups. We first use the universal property with no spanning
tree relations, then pass to loops based at a vertex. -/
theorem finiteGraphOfGroups_exists_finite_representation
    {Γ : SerreGraph.{u,v}} (A : GraphOfGroups.{u,v,w,x} Γ) [Finite Γ.V]
    [∀ v : Γ.V, Finite (A.vertexGroup v)] (T : Γ.SpanningTree) :
    ∃ (P : Type (max u w)) (_ : Group P) (_ : Finite P) (φ : A.π₁Tree T.darts →* P),
      ∀ v, Function.Injective (φ.comp (GraphOfGroups.π₁Tree.of T.darts v)) := by
  classical
  let P := ∀ v : Γ.V, A.vertexGroup v
  let _ : Finite P := inferInstanceAs (Finite (∀ v : Γ.V, A.vertexGroup v))
  let j (v : Γ.V) : A.vertexGroup v →* P := MonoidHom.mulSingle A.vertexGroup v
  have hj (v : Γ.V) : Function.Injective (j v) := Pi.mulSingle_injective v
  let ρ (v : Γ.V) : A.vertexGroup v →* Equiv.Perm P := (rightRegularHom P).comp (j v)
  have hρ (v : Γ.V) : Function.Injective (ρ v) := (rightRegularHom_injective P).comp (hj v)
  have hex (e : Γ.E) : ∃ t : Equiv.Perm P, ∀ c,
      t * ρ (Γ.tgt e) (A.ω e c) * t⁻¹ = ρ (Γ.src e) (A.α e c) :=
    exists_regular_conjugator ((j (Γ.tgt e)).comp (A.ω e)) ((j (Γ.src e)).comp (A.α e))
      ((hj _).comp (A.ω_injective e)) ((hj _).comp (A.α_injective e))
  choose t ht using hex
  obtain ⟨O,hO⟩ := Γ.exists_isOrientation
  let h (e : Γ.E) : Equiv.Perm P := if e ∈ O then t e else (t (Γ.rev e))⁻¹
  have hrev (e : Γ.E) : h (Γ.rev e) = (h e)⁻¹ := by
    by_cases he : e ∈ O
    · have hn := SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO e he
      simp [h,he,hn,Γ.rev_rev]
    · have hh := (SerreGraph.IsOrientation.mem_rev_iff Γ hO e).mpr he
      simp [h,he,hh]
  have hrel (e : Γ.E) (c : A.edgeGroup (Γ.toGeomEdge e)) :
      h e * ρ (Γ.tgt e) (A.ω e c) * (h e)⁻¹ = ρ (Γ.src e) (A.α e c) := by
    by_cases he : e ∈ O
    · simpa [h,he] using ht e c
    · have hh := ht (Γ.rev e) ((MulEquiv.cast (M := A.edgeGroup) (Γ.toGeomEdge_rev e).symm) c)
      rw [A.α_rev_apply,A.ω_rev_apply] at hh
      simp only [MulEquiv.cast_apply,cast_cast,cast_eq] at hh
      have hcast (a b : Γ.V) (hab : a = b) (z : A.vertexGroup a) :
          ρ b (cast (congrArg A.vertexGroup hab) z) = ρ a z := by subst b; rfl
      rw [hcast _ _ (Γ.tgt_rev e).symm] at hh
      change t (Γ.rev e) * ρ (Γ.src e) (A.α e c) * (t (Γ.rev e))⁻¹ =
        ρ (Γ.tgt e) (A.ω e c) at hh
      simp only [h,he,ite_false,inv_inv]
      rw [← hh]
      group
  let ψ : A.π₁Tree ∅ →* Equiv.Perm P := GraphOfGroups.π₁Tree.lift ρ h
    (fun _ he => False.elim he) hrev hrel
  obtain ⟨a⟩ := (Γ.connected_iff.mp (Γ.nonempty_spanningTree_iff.mp ⟨T⟩)).1
  let φ : A.π₁Tree T.darts →* Equiv.Perm P :=
    ψ.comp ((GraphOfGroups.π₁.toπ₁Tree A a ∅).comp (T.π₁Equivπ₁Tree a A).symm.toMonoidHom)
  refine ⟨Equiv.Perm P,inferInstance,inferInstance,φ,?_⟩
  intro v x y he
  change φ (GraphOfGroups.π₁Tree.of T.darts v x) =
    φ (GraphOfGroups.π₁Tree.of T.darts v y) at he
  simp only [φ,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    T.π₁Equivπ₁Tree_symm_of,GraphOfGroups.π₁.toπ₁Tree_vertexHom,map_mul,map_inv] at he
  have hx (z : A.vertexGroup v) : ψ (GraphOfGroups.π₁Tree.of ∅ v z) = ρ v z :=
    GraphOfGroups.π₁Tree.lift_of _ _ _ _ _ v z
  rw [hx,hx] at he
  exact hρ v (mul_left_cancel (mul_right_cancel he))

theorem finiteGraphOfGroups_virtuallyFree {Γ : SerreGraph.{u,v}} (A : GraphOfGroups.{u,v,w,x} Γ)
    [Finite Γ.V] [∀ v : Γ.V, Finite (A.vertexGroup v)] (T : Γ.SpanningTree) :
    Group.IsVirtuallyFree (A.π₁Tree T.darts) := by
  obtain ⟨P,hP,hF,φ,hφ⟩ := finiteGraphOfGroups_exists_finite_representation A T
  let _ := hP
  let _ := hF
  exact ⟨⟨φ.ker,Subgroup.finiteIndex_ker φ,
    GraphOfGroups.π₁Tree.isFreeGroup_ker_of_injective_of T A φ hφ⟩⟩

/-- A cocompact action without inversions on a tree with finite vertex
stabilizers is virtually free. Only finite vertex-orbit space is needed. -/
theorem virtuallyFree_of_treeAction {Γ : SerreGraph.{u,v}} {G : Type w} [Group G]
    [MulAction G Γ.V] [MulAction G Γ.E] [Γ.IsGraphAction G] [Γ.HasNoInversions G]
    [Finite (Γ.quotientGraph G).V] [∀ a : Γ.V, Finite (MulAction.stabilizer G a)]
    (hΓ : Γ.IsTree) : Group.IsVirtuallyFree G := by
  obtain ⟨T,L,⟨e⟩⟩ := SerreGraph.exists_quotientGraphOfGroups_equiv Γ G hΓ
  let _ (v : (Γ.quotientGraph G).V) : Finite (L.quotientGraphOfGroups.vertexGroup v) := by
    rw [L.quotientGraphOfGroups_vertexGroup]
    infer_instance
  exact (finiteGraphOfGroups_virtuallyFree L.quotientGraphOfGroups T).of_mulEquiv e

end ThompsonLean
