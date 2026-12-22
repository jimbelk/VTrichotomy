import CaretBounds
import CoverCounting
import NeutralFreeProducts

namespace Trichotomy
open Set PaperLib
open scoped Pointwise BigOperators

/-- Lemma 4.2 with an indexed finite cover: simultaneously translate the
original endpoint set many times and then select one element per row. -/
theorem disjointEndpoint_activeCover {G : Subgroup V} {I : Type*} [Finite I]
    (P : Group.Generators G I) {X : Set Cantor} (hX : X.Nonempty)
    (hInv : ∀ g : G, MapsTo ((g : V) • ·) X X)
    (hInf : ∀ x ∈ X, (MulAction.orbit G x).Infinite)
    {s : ℕ} (a : Fin s → G)
    (hPure : ∀ j, Pure (a j : V))
    (hcover : ∀ x ∈ X, ∃ j, x ∉ identityLocus (a j : V)) :
    ∃ (k : ℕ) (b : Fin k → G), 0 < k ∧ (∀ i, Pure (b i : V)) ∧
      (∀ i, ∃ t : G, ∃ j : Fin s, b i = t*a j*t⁻¹) ∧
      (∀ x ∈ X, ∃ i, x ∉ identityLocus (b i : V)) ∧
      Pairwise (fun i j => Disjoint (X ∩ activeFixed (b i : V)) (X ∩ activeFixed (b j : V))) := by
  classical
  have hs : 0 < s := by
    obtain ⟨x,hx⟩ := hX
    obtain ⟨j,_⟩ := hcover x hx
    exact Nat.zero_lt_of_lt j.isLt
  let E := ⋃ j : Fin s, X ∩ activeFixed (a j : V)
  have hE : E.Finite := finite_iUnion fun j => (activeFixed_finite _).subset inter_subset_right
  let p := hE.toFinset.card
  have hEX : E ⊆ X := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact hj.1
  let _ : Fintype I := Fintype.ofFinite I
  let C := Finset.univ.sup fun i : I => caretCount (P.val i : V)
  let C₀ := Finset.univ.sup fun j : Fin s => caretCount (a j : V)
  have hC (i : I) : caretCount (P.val i : V) ≤ C := Finset.le_sup (f := fun i : I => caretCount (P.val i : V)) (Finset.mem_univ i)
  have hC₀ (j : Fin s) : caretCount (a j : V) ≤ C₀ := Finset.le_sup (f := fun j : Fin s => caretCount (a j : V)) (Finset.mem_univ j)
  obtain ⟨k,hk,hcount⟩ := exists_cover_counting_threshold p s C C₀ hs
  have hdisp (F : Finset Cantor) : ∃ t : G,
      P.wordLength t ≤ avoidanceBound p F.card ∧
      Disjoint (t • (hE.toFinset : Set Cantor)) (F : Set Cantor) :=
    finiteSet_displacement_length P hE.toFinset F
      (fun x hx => hInf x (hEX (hE.mem_toFinset.mp hx))) F.card le_rfl
  obtain ⟨t,ht,hd⟩ := bounded_disjoint_copies P.wordLength hE.toFinset (avoidanceBound p)
    (avoidanceBound_mono p) hdisp k
  let c : Fin k → Fin s → G := fun i j => t i*a j*(t i)⁻¹
  have hEdis : Pairwise fun i j => Disjoint ((t i : V) • E) ((t j : V) • E) := by
    intro i j hij
    have hh := hd hij
    rw [hE.coe_toFinset] at hh
    exact hh
  have hce (i : Fin k) (j : Fin s) :
      X ∩ activeFixed (c i j : V) ⊆ (t i : V) • E := by
    intro x hx
    rw [mem_smul_set_iff_inv_smul_mem]
    have hxa := hx.2
    change x ∈ activeFixed ((t i : V)*(a j : V)*(t i : V)⁻¹) at hxa
    rw [activeFixed_conj,mem_smul_set_iff_inv_smul_mem] at hxa
    exact mem_iUnion.mpr ⟨j,hInv (t i)⁻¹ hx.1,hxa⟩
  have hcc (i : Fin k) (x : Cantor) (hx : x ∈ X) : ∃ j, x ∉ identityLocus (c i j : V) := by
    obtain ⟨j,hj⟩ := hcover ((t i : V)⁻¹ • x) (hInv (t i)⁻¹ hx)
    refine ⟨j,?_⟩
    change x ∉ identityLocus ((t i : V)*(a j : V)*(t i : V)⁻¹)
    rwa [identityLocus_conj,mem_smul_set_iff_inv_smul_mem]
  have hCaret (i : Fin k) (j : Fin s) :
      caretCount (c i j : V) ≤ 2*C*avoidanceBound p (p*k)+C₀ := by
    have hc := caretCount_le_wordLength P hC (t i)
    have hlen := ht i
    change P.wordLength (t i) ≤ avoidanceBound p (p*k) at hlen
    have hc' := hc.trans (Nat.mul_le_mul_left C hlen)
    have h₁ := caretCount_mul_le ((t i : V)*(a j : V)) (t i : V)⁻¹
    have h₂ := caretCount_mul_le (t i : V) (a j : V)
    rw [caretCount_inv] at h₁
    change caretCount ((t i : V)*(a j : V)*(t i : V)⁻¹) ≤ _
    have h₃ := hC₀ j
    rw [show 2*C*avoidanceBound p (p*k) = C*avoidanceBound p (p*k)+C*avoidanceBound p (p*k) by ring]
    omega
  obtain ⟨M,hM,hConst⟩ := exists_membership_atoms (fun ij : Fin k × Fin s => (c ij.1 ij.2 : V))
  have hM' : M.numLeaves ≤ coverAtomBound p s C C₀ k := by
    apply hM.trans
    unfold coverAtomBound
    have hsum : (∑ ij : Fin k × Fin s, caretCount (c ij.1 ij.2 : V)) ≤
        ∑ _ij : Fin k × Fin s, (2*C*avoidanceBound p (p*k)+C₀) :=
      Finset.sum_le_sum (fun ij _ => hCaret ij.1 ij.2)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at hsum
    exact Nat.add_le_add_left (show (∑ ij : Fin k × Fin s, caretCount (c ij.1 ij.2 : V)) ≤ k*s*(2*C*avoidanceBound p (p*k)+C₀) by exact_mod_cast hsum) 1
  let Q := {q : Fin M.numLeaves // ∃ x ∈ X, x ∈ PiNat.wordCylinder (M.leafAddr q)}
  let _ : Fintype Q := Fintype.ofFinite Q
  have hQ : Fintype.card Q ≤ M.numLeaves := by
    simpa using Fintype.card_le_of_injective (fun q : Q => q.val) Subtype.val_injective
  let rep : Q → Cantor := fun q => Classical.choose q.property
  have hrep (q : Q) : rep q ∈ X ∧ rep q ∈ PiNat.wordCylinder (M.leafAddr q.val) :=
    Classical.choose_spec q.property
  let good : Q → Fin k → Fin s → Prop := fun q i j => rep q ∉ identityLocus (c i j : V)
  have hgood : ∀ q i, ∃ j, good q i j := fun q i => hcc i _ (hrep q).1
  have hcount' : Fintype.card Q * (s-1)^k < s^k :=
    (Nat.mul_le_mul_right _ (hQ.trans hM')).trans_lt hcount
  obtain ⟨f,hf⟩ := select_cover good hgood hcount'
  let b : Fin k → G := fun i => c i (f i)
  refine ⟨k,b,hk,fun i => (hPure (f i)).conj (t i),fun i => ⟨t i,f i,rfl⟩,?_,?_⟩
  · intro x hx
    let j := M.leafIdx x
    have hxj := M.mem_wordCylinder_leafAddr_leafIdx x
    let q : Q := ⟨j,x,hx,hxj⟩
    obtain ⟨i,hi⟩ := hf q
    refine ⟨i,?_⟩
    have he := hConst j (i,f i) x (rep q) hxj (hrep q).2
    exact fun hxI => hi (he.mp hxI)
  · intro i j hij
    exact (hEdis hij).mono (hce i (f i)) (hce j (f j))

/-- Powers of words remain in the ambient subgroup. -/
theorem powerProduct_mem (G : Subgroup V) (l : List V) (n : ℕ)
    (h : ∀ b ∈ l, b ∈ G) : powerProduct n l ∈ G := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [powerProduct_cons]
    exact G.mul_mem (ih (fun c hc => h c (by simp [hc]))) (G.pow_mem (h b (by simp)) n)

/-- A finite pure active cover on the invariant set can be replaced by a
single pure element, using exactly the disjoint-endpoint construction. -/
theorem neutralFree_of_activeCover {G : Subgroup V} {I : Type*} [Finite I]
    (P : Group.Generators G I) {X : Set Cantor} (hX : IsClosed X) (hNE : X.Nonempty)
    (hInv : ∀ g : G, MapsTo ((g : V) • ·) X X)
    (hInf : ∀ x ∈ X, (MulAction.orbit G x).Infinite)
    {s : ℕ} (a : Fin s → G) (hPure : ∀ j, Pure (a j : V))
    (hcover : ∀ x ∈ X, ∃ j, x ∉ identityLocus (a j : V)) :
    ∃ g : G, Pure (g : V) ∧ Disjoint X (identityLocus (g : V)) := by
  obtain ⟨k,b,_,hb,_,hbc,hbd⟩ := disjointEndpoint_activeCover P hNE hInv hInf a hPure hcover
  let l := List.ofFn fun i : Fin k => (b i : V)
  have hl (g : V) (hg : g ∈ l) : ∃ i : Fin k, (b i : V) = g := by
    exact (List.mem_ofFn' _ _).mp hg
  have hP (g : V) (hg : g ∈ l) : Pure g := by
    obtain ⟨i,rfl⟩ := hl g hg
    exact hb i
  have hI (g : V) (hg : g ∈ l) : MapsTo (g • ·) X X ∧ MapsTo (g⁻¹ • ·) X X := by
    obtain ⟨i,rfl⟩ := hl g hg
    exact ⟨hInv (b i),hInv (b i)⁻¹⟩
  have hD (g : V) (hg : g ∈ l) (g' : V) (hg' : g' ∈ l) (hne : g ≠ g') :
      Disjoint (X ∩ activeFixed g) (X ∩ activeFixed g') := by
    obtain ⟨i,rfl⟩ := hl g hg
    obtain ⟨j,rfl⟩ := hl g' hg'
    exact hbd (fun he => hne (congrArg (fun i => (b i : V)) he))
  have hcv (x : Cantor) (hx : x ∈ X) : ∃ g ∈ l,x ∉ identityLocus g := by
    obtain ⟨i,hi⟩ := hbc x hx
    exact ⟨b i,(List.mem_ofFn' _ _).mpr ⟨i,rfl⟩,hi⟩
  obtain ⟨N,hN⟩ := disjointEndpoint_product_neutralFree l hX hP hI (opposite_sign_disjoint hD) hcv
  obtain ⟨m,_,hp,hnf⟩ := hN N le_rfl
  have hmem : powerProduct N l ∈ G := powerProduct_mem G l N fun g hg => by
    obtain ⟨i,rfl⟩ := hl g hg
    exact (b i).property
  exact ⟨⟨_,G.pow_mem hmem m⟩,hp,hnf⟩

/-- Theorem 4.4, for an arbitrary finitely generated subgroup of V. -/
theorem exists_pure_neutralFree {G : Subgroup V} (hG : G.FG) {X : Set Cantor}
    (hX : IsClosed X) (hNE : X.Nonempty)
    (hInv : ∀ g : G, MapsTo ((g : V) • ·) X X)
    (hInf : ∀ x ∈ X, (MulAction.orbit G x).Infinite) :
    ∃ g : G, Pure (g : V) ∧ Disjoint X (identityLocus (g : V)) := by
  classical
  obtain ⟨L,hL,hBG⟩ := exists_boundedGeneration hG
  obtain ⟨t,ht⟩ := hBG.finite_globalActive_cover hL
  have hXA : X ⊆ globalActive G := by
    intro x hx
    by_contra hn
    have hxn : x ∈ globalNeutral G := not_not.mp hn
    have hf := hBG.finite_orbit_on_neutralCylinder hL hxn (mem_prefix x (neutralD L))
    exact (hInf x hx) hf
  let s := Fintype.card t
  let e : Fin s ≃ t := (Fintype.equivFin t).symm
  let a : Fin s → G := fun i => ⟨(e i).val.val,(e i).val.property.1⟩
  have hap (i : Fin s) : Pure (a i : V) := (e i).val.property.2.1
  have hac (x : Cantor) (hx : x ∈ X) : ∃ j, x ∉ identityLocus (a j : V) := by
    have h := hXA hx
    rw [ht] at h
    obtain ⟨b,hb,hxb⟩ := mem_iUnion₂.mp h
    let j := e.symm ⟨b,hb⟩
    refine ⟨j,?_⟩
    have he : a j = ⟨b.val,b.property.1⟩ := by simp [a,j]
    rw [he]
    exact hxb
  have hFG : Group.FG G := (Group.fg_iff_subgroup_fg G).mpr hG
  obtain ⟨S,hS,hSf⟩ := Group.fg_iff.mp hFG
  let _ : Finite S := hSf.to_subtype
  exact neutralFree_of_activeCover (Group.Generators.ofSet hS) hX hNE hInv hInf a hap hac

end Trichotomy
