import EndpointKernels
import FiniteDisplacement

/-! # Large products of disjoint-endpoint pure elements.
We work with integer prefix displacements, so pointwise contraction is strict
positivity, including at isolated points of a relative invariant closed set.
-/
namespace Trichotomy
open Set Filter
open scoped Pointwise Topology

theorem sink_trap_inside {g : V} {q : Cantor} (hq : q ∈ sinks g)
    {B : Set Cantor} (hB : IsOpen B) (hqB : q ∈ B) :
    ∃ u v : Word, q ∈ PiNat.wordCylinder u ∧ PiNat.wordCylinder u ⊆ B ∧
      v ≠ [] ∧ Branch g u (u++v) := by
  obtain ⟨O,⟨y,k,rfl⟩,hqO,hOB⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hqB hB
  obtain ⟨u,v,hlen,hqu,hv,hbr⟩ := sink_trapping hq k
  have hqy : q ∈ PiNat.wordCylinder (initialWord y k) := by
    simpa [initialWord,PiNat.wordCylinder_reverse_res] using hqO
  have hpre : initialWord y k <+: u := by
    rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hqy hqu with hp | hp
    · exact hp
    · have heq := hp.eq_of_length_le (show (initialWord y k).length ≤ u.length by simpa using hlen)
      rw [heq]
  refine ⟨u,v,hqu,Subset.trans hpre.wordCylinder_subset ?_,hv,hbr⟩
  simpa [initialWord,PiNat.wordCylinder_reverse_res] using hOB

theorem Branch.displacement_pos_on_trap {g : V} {u v : Word}
    (hbr : Branch g u (u++v)) (hv : v ≠ []) (x : Cantor) (hx : x ∈ PiNat.wordCylinder u) :
    1 ≤ displacement g x := by
  rw [hbr.displacement_eq hx,branchChange,List.length_append]
  have hp := List.length_pos_iff.mpr hv
  omega

theorem displacement_pow_lower {g : V} {B : Set Cantor}
    (hB : MapsTo (g • ·) B B) (hpos : ∀ x ∈ B, 1 ≤ displacement g x)
    (n : ℕ) (x : Cantor) (hx : x ∈ B) : (n : ℤ) ≤ displacement (g^n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',displacement_mul]
    have hh := hpos _ (mapsTo_pow hB n hx)
    change 1 ≤ displacement g (g^n • x) at hh
    omega

/-- Uniform displacement growth on a compact active set in a closed invariant
set, with the traps chosen in any open neighborhood of its relative sinks. -/
theorem Pure.eventually_trap_positive {g : V} (hp : Pure g) {X Q B : Set Cantor}
    (hX : IsClosed X) (hInv : MapsTo (g • ·) X X) (hQ : IsCompact Q)
    (hQX : Q ⊆ X) (hact : Q ⊆ (identityLocus g)ᶜ)
    (hno : Disjoint Q (sources g)) (hB : IsOpen B) (hSink : X ∩ sinks g ⊆ B) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Q, g^n • x ∈ B ∧ 0 < displacement (g^n) x := by
  classical
  let E := X ∩ sinks g
  have hc : ∀ q : E, ∃ u v : Word, (q : Cantor) ∈ PiNat.wordCylinder u ∧
    PiNat.wordCylinder u ⊆ B ∧ v ≠ [] ∧ Branch g u (u++v) := fun q =>
      sink_trap_inside q.property.2 hB (hSink q.property)
  choose u v hq hu hv hbr using hc
  let W := ⋃ q : E, PiNat.wordCylinder (u q)
  have hWB : W ⊆ B := by
    intro x hx
    obtain ⟨q,hxq⟩ := mem_iUnion.mp hx
    exact hu q hxq
  have hWpos : ∀ x ∈ W, 1 ≤ displacement g x := by
    intro x hx
    obtain ⟨q,hxq⟩ := mem_iUnion.mp hx
    exact (hbr q).displacement_pos_on_trap (hv q) _ hxq
  obtain ⟨hWO,hWI⟩ := trapping_union u v hbr
  have hlim : ∀ x ∈ Q, ∃ q ∈ W, Tendsto (fun n : ℕ => g^n • x) atTop (𝓝 q) := by
    intro x hx
    obtain ⟨q,hqs,ht⟩ := hp.forward_limit (hact hx) (Set.disjoint_left.mp hno hx)
    have hqX := hX.mem_of_tendsto ht (Eventually.of_forall fun n => mapsTo_pow hInv n (hQX hx))
    exact ⟨q,mem_iUnion.mpr ⟨⟨q,hqX,hqs⟩,hq _⟩,ht⟩
  obtain ⟨N,hN⟩ := uniform_entrance_of_limits hWO hWI hQ hlim
  obtain ⟨D,hD⟩ := exists_tableBound (g^N)
  refine ⟨N+D+1,?_⟩
  intro n hn x hx
  have hle : N ≤ n := by omega
  have h₁ := mapsTo_pow_of_ge hWI hN hle hx
  refine ⟨hWB h₁,?_⟩
  have h₂ := displacement_pow_lower hWI hWpos (n-N) (g^N • x) (hN x hx)
  have h₃ := (hD.displacement_bounds x).1
  rw [← Nat.sub_add_cancel hle,pow_add,displacement_mul]
  omega

/-- Each sufficiently large positive power preserves the clopen portion of X
containing its relative sinks and avoiding its relative sources. It has
nonnegative displacement there, strictly positive away from its neutral locus. -/
theorem Pure.eventually_preserves_clopen_side {g : V} (hp : Pure g)
    {X B : Set Cantor} (hX : IsClosed X) (hInv : MapsTo (g • ·) X X)
    (hB : IsClopen B) (hSink : X ∩ sinks g ⊆ B)
    (hSource : Disjoint (X ∩ B) (sources g)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ X ∩ B,
      g^n • x ∈ X ∩ B ∧ 0 ≤ displacement (g^n) x ∧
      (displacement (g^n) x = 0 → x ∈ identityLocus g ∧ g^n • x = x) := by
  let Q := (X ∩ B) ∩ (identityLocus g)ᶜ
  have hQ : IsCompact Q :=
    ((hX.inter hB.isClosed).inter (isClopen_identityLocus g).isOpen.isClosed_compl).isCompact
  obtain ⟨N,hN⟩ := hp.eventually_trap_positive hX hInv hQ
    (inter_subset_left.trans inter_subset_left) inter_subset_right
    (hSource.mono_left inter_subset_left) hB.isOpen hSink
  refine ⟨N,?_⟩
  intro n hn x hx
  by_cases hxI : x ∈ identityLocus g
  · have hf := smul_eq_of_mem_identityLocus hxI
    have hz := displacement_eq_zero_of_mem_identityLocus hxI
    have hpow := pow_smul_of_fixed hf n
    have hzp : displacement (g^n) x = 0 := by rw [displacement_pow_of_fixed hf,hz,mul_zero]
    exact ⟨by rw [hpow]; exact hx,by omega,fun _ => ⟨hxI,hpow⟩⟩
  · obtain ⟨hy,hpos⟩ := hN n hn x ⟨hx,hxI⟩
    exact ⟨⟨mapsTo_pow hInv n hx.1,hy⟩,hpos.le,fun h => False.elim (hpos.ne' h)⟩

/-- Apply the first factor first, as in b_k^n ... b_1^n. -/
def powerProduct (n : ℕ) : List V → V
  | [] => 1
  | b::l => powerProduct n l * b^n

@[simp] theorem powerProduct_nil (n : ℕ) : powerProduct n [] = 1 := rfl
@[simp] theorem powerProduct_cons (n : ℕ) (b : V) (l : List V) :
    powerProduct n (b::l) = powerProduct n l * b^n := rfl

theorem powerProduct_append (n : ℕ) (l l' : List V) :
    powerProduct n (l++l') = powerProduct n l' * powerProduct n l := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih,mul_assoc]

theorem powerProduct_inverse (n : ℕ) (l : List V) :
    powerProduct n (l.reverse.map Inv.inv) = (powerProduct n l)⁻¹ := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,powerProduct_append,
      powerProduct_cons,powerProduct_nil,one_mul,ih,inv_pow,mul_inv_rev]

/-- Compose individual side estimates; if total displacement is zero, every
factor has an identity germ at the original point. -/
theorem powerProduct_side {Y : Set Cantor} {n : ℕ} (l : List V)
    (h : ∀ b ∈ l, ∀ x ∈ Y, b^n • x ∈ Y ∧ 0 ≤ displacement (b^n) x ∧
      (displacement (b^n) x = 0 → x ∈ identityLocus b ∧ b^n • x = x)) :
    ∀ x ∈ Y, powerProduct n l • x ∈ Y ∧ 0 ≤ displacement (powerProduct n l) x ∧
      (displacement (powerProduct n l) x = 0 → ∀ b ∈ l, x ∈ identityLocus b) := by
  induction l with
  | nil =>
    intro x hx
    simp [hx]
  | cons b l ih =>
    intro x hx
    have hb := h b (by simp) x hx
    obtain ⟨hy,hpos,hzero⟩ := ih (fun c hc => h c (by simp [hc])) _ hb.1
    rw [powerProduct_cons,displacement_mul,mul_smul]
    refine ⟨hy,by omega,?_⟩
    intro hz c hc
    have hbzero := hb.2.2 (by omega)
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hbzero.1
    · have hz' := hzero (by omega) c hc
      simpa only [hbzero.2] using hz'

theorem powerProduct_eventually_side (l : List V) {X B : Set Cantor}
    (hX : IsClosed X) (hB : IsClopen B)
    (h : ∀ b ∈ l, Pure b ∧ MapsTo (b • ·) X X ∧
      X ∩ sinks b ⊆ B ∧ Disjoint (X ∩ B) (sources b)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ X ∩ B, powerProduct n l • x ∈ X ∩ B ∧
      0 ≤ displacement (powerProduct n l) x ∧
      (displacement (powerProduct n l) x = 0 → ∀ b ∈ l, x ∈ identityLocus b) := by
  have finiteThreshold : ∃ N : ℕ, ∀ n ≥ N, ∀ b ∈ l, ∀ x ∈ X ∩ B,
      b^n • x ∈ X ∩ B ∧ 0 ≤ displacement (b^n) x ∧
      (displacement (b^n) x = 0 → x ∈ identityLocus b ∧ b^n • x = x) := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons b l ih =>
      obtain ⟨N,hN⟩ := ih (fun c hc => h c (by simp [hc]))
      obtain ⟨hb,hInv,hSink,hSource⟩ := h b (by simp)
      obtain ⟨M,hM⟩ := hb.eventually_preserves_clopen_side hX hInv hB hSink hSource
      refine ⟨max N M,?_⟩
      intro n hn c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hM n (le_trans (le_max_right _ _) hn)
      · exact hN n (le_trans (le_max_left _ _) hn) c hc
  obtain ⟨N,hN⟩ := finiteThreshold
  exact ⟨N,fun n hn => powerProduct_side l (hN n hn)⟩

/-- Finite disjoint sets of Cantor rays admit a clopen separator. -/
theorem finite_clopen_separator {P Q : Set Cantor} (hP : P.Finite) (hQ : Q.Finite)
    (hd : Disjoint P Q) : ∃ W : Set Cantor, IsClopen W ∧ Q ⊆ W ∧ Disjoint P W := by
  classical
  have hc : ∀ q : Q, ∃ u : Word, (q : Cantor) ∈ PiNat.wordCylinder u ∧
    PiNat.wordCylinder u ⊆ Pᶜ := by
    intro q
    obtain ⟨O,⟨y,k,rfl⟩,hq,hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open
        (Set.disjoint_right.mp hd q.property) hP.isClosed.isOpen_compl
    exact ⟨initialWord y k,by simpa [initialWord,PiNat.wordCylinder_reverse_res] using hq,
      by simpa [initialWord,PiNat.wordCylinder_reverse_res] using hsub⟩
  choose u hu hsub using hc
  let W := ⋃ q : Q, PiNat.wordCylinder (u q)
  let _ : Finite Q := hQ.to_subtype
  refine ⟨W,isClopen_iUnion_of_finite fun q => PiNat.isClopen_wordCylinder _,?_,?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hu _⟩
  · apply Set.disjoint_left.mpr
    intro x hx hW
    obtain ⟨q,hxq⟩ := mem_iUnion.mp hW
    exact hsub q hxq hx

/-- Positive displacement on a forward invariant set persists under all
positive powers, without any requirement that the starting point is fixed. -/
theorem displacement_pow_pos {g : V} {Y : Set Cantor}
    (hY : MapsTo (g • ·) Y Y) (hp : ∀ x ∈ Y, 0 < displacement g x)
    {m : ℕ} (hm : 0 < m) {x : Cantor} (hx : x ∈ Y) :
    0 < displacement (g^m) x := by
  have h := displacement_pow_lower hY (fun x hx => by have := hp x hx; omega) m x hx
  omega


/-- Lemma 4.3. We can choose complementary clopen sides, with the relatively
signed endpoint sets on opposite sides. The large powers preserve their
respective sides; strict displacement follows from the active cover. -/
theorem disjointEndpoint_product_neutralFree (l : List V) {X : Set Cantor}
    (hX : IsClosed X)
    (hPure : ∀ b ∈ l, Pure b)
    (hInv : ∀ b ∈ l, MapsTo (b • ·) X X ∧ MapsTo (b⁻¹ • ·) X X)
    (hdis : ∀ a ∈ l, ∀ b ∈ l, Disjoint (X ∩ sources a) (X ∩ sinks b))
    (hcover : ∀ x ∈ X, ∃ b ∈ l, x ∉ identityLocus b) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, 0 < m ∧ Pure ((powerProduct n l)^m) ∧
      Disjoint X (identityLocus ((powerProduct n l)^m)) := by
  classical
  let P := ⋃ b ∈ l.toFinset, X ∩ sources b
  let Q := ⋃ b ∈ l.toFinset, X ∩ sinks b
  have hp : P.Finite := l.toFinset.finite_toSet.biUnion fun b _ => (sources_finite b).subset inter_subset_right
  have hq : Q.Finite := l.toFinset.finite_toSet.biUnion fun b _ => (sinks_finite b).subset inter_subset_right
  have hd : Disjoint P Q := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp hx
    obtain ⟨b,hb,hxb⟩ := mem_iUnion₂.mp hy
    exact Set.disjoint_left.mp (hdis a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)) hxa hxb
  obtain ⟨W,hW,hQW,hPW⟩ := finite_clopen_separator hp hq hd
  let U := Wᶜ
  have hUW : IsClopen U := hW.compl
  have h₁ (b : V) (hb : b ∈ l) : X ∩ sinks b ⊆ W :=
    fun x hx => hQW (mem_iUnion₂.mpr ⟨b,List.mem_toFinset.mpr hb,hx⟩)
  have h₂ (b : V) (hb : b ∈ l) : Disjoint (X ∩ W) (sources b) := by
    apply Set.disjoint_left.mpr
    intro x hx hxs
    exact Set.disjoint_left.mp hPW (mem_iUnion₂.mpr ⟨b,List.mem_toFinset.mpr hb,⟨hx.1,hxs⟩⟩) hx.2
  obtain ⟨N,hN⟩ := powerProduct_eventually_side l hX hW
    (fun b hb => ⟨hPure b hb,(hInv b hb).1,h₁ b hb,h₂ b hb⟩)
  let l' := l.reverse.map Inv.inv
  have hb' (b : V) (hb : b ∈ l') : Pure b ∧ MapsTo (b • ·) X X ∧
      X ∩ sinks b ⊆ U ∧ Disjoint (X ∩ U) (sources b) := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    have ha' := List.mem_reverse.mp ha
    refine ⟨(hPure a ha').inv,(hInv a ha').2,?_,?_⟩
    · rw [sinks_inv]
      intro x hx
      exact Set.disjoint_left.mp hPW (mem_iUnion₂.mpr ⟨a,List.mem_toFinset.mpr ha',hx⟩)
    · rw [sources_inv]
      apply Set.disjoint_left.mpr
      intro x hx hxs
      exact hx.2 (h₁ a ha' ⟨hx.1,hxs⟩)
  obtain ⟨M,hM⟩ := powerProduct_eventually_side l' hX hUW hb'
  refine ⟨max N M,?_⟩
  intro n hn
  let g := powerProduct n l
  have hf (x : Cantor) (hx : x ∈ X ∩ W) : g • x ∈ X ∩ W ∧ 0 < displacement g x := by
    obtain ⟨hy,hp,hz⟩ := hN n (le_trans (le_max_left _ _) hn) x hx
    obtain ⟨b,hb,hxb⟩ := hcover x hx.1
    exact ⟨hy,lt_of_le_of_ne hp (fun hn => hxb (hz hn.symm b hb))⟩
  have hh (x : Cantor) (hx : x ∈ X ∩ U) : g⁻¹ • x ∈ X ∩ U ∧ 0 < displacement g⁻¹ x := by
    have he : powerProduct n l' = g⁻¹ := powerProduct_inverse n l
    obtain ⟨hy,hp,hz⟩ := hM n (le_trans (le_max_right _ _) hn) x hx
    rw [he] at hy hp hz
    obtain ⟨b,hb,hxb⟩ := hcover x hx.1
    have hb' : b⁻¹ ∈ l' := List.mem_map.mpr ⟨b,List.mem_reverse.mpr hb,rfl⟩
    have hne : displacement g⁻¹ x ≠ 0 := by
      intro hh
      have hh' := hz hh b⁻¹ hb'
      rw [identityLocus_inv] at hh'
      exact hxb hh'
    exact ⟨hy,lt_of_le_of_ne hp hne.symm⟩
  obtain ⟨m,hm,hpure⟩ := exists_pure_power g
  refine ⟨m,hm,hpure,Set.disjoint_left.mpr ?_⟩
  intro x hx hxI
  by_cases hxW : x ∈ W
  · have hpos := displacement_pow_pos (fun x hx => (hf x hx).1) (fun x hx => (hf x hx).2) hm
      (show x ∈ X ∩ W from ⟨hx,hxW⟩)
    exact hpos.ne' (displacement_eq_zero_of_mem_identityLocus hxI)
  · have hpos := displacement_pow_pos (fun x hx => (hh x hx).1) (fun x hx => (hh x hx).2) hm
      (show x ∈ X ∩ U from ⟨hx,hxW⟩)
    have hI : x ∈ identityLocus ((g⁻¹)^m) := by rw [inv_pow,identityLocus_inv]; exact hxI
    exact hpos.ne' (displacement_eq_zero_of_mem_identityLocus hI)

/-- Pairwise disjoint full endpoint sets imply the opposite-sign separation
used by the product proof, also when the list contains repeated entries. -/
theorem opposite_sign_disjoint {l : List V} {X : Set Cantor}
    (h : ∀ a ∈ l, ∀ b ∈ l, a ≠ b →
      Disjoint (X ∩ activeFixed a) (X ∩ activeFixed b)) :
    ∀ a ∈ l, ∀ b ∈ l, Disjoint (X ∩ sources a) (X ∩ sinks b) := by
  intro a ha b hb
  by_cases hab : a = b
  · subst b
    exact Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge hy.2.2.le) hx.2.2
  · exact (h a ha b hb hab).mono
      (inter_subset_inter_right _ (sources_subset_activeFixed a))
      (inter_subset_inter_right _ (sinks_subset_activeFixed b))


theorem activeFixed_conj (a h : V) :
    activeFixed (h*a*h⁻¹) = h • activeFixed a := by
  ext x
  simp only [activeFixed_eq,sinks_conj,sources_conj,mem_smul_set_iff_inv_smul_mem,mem_union]

theorem activeFixed_inv (a : V) : activeFixed a⁻¹ = activeFixed a := by
  rw [activeFixed_eq,activeFixed_eq,sinks_inv,sources_inv,union_comm]

/-- Lemma 4.5: no finite-generation assumption on D. Only forward conjugation
by c is required for the commutators to belong to D. -/
theorem normalized_neutralFree_commutators (D : Subgroup V) {c : V} (hc : Pure c)
    {X : Set Cantor} (hX : IsClosed X) (hNE : X.Nonempty)
    (hDX : ∀ d ∈ D, MapsTo (d • ·) X X)
    (hCX : MapsTo (c • ·) X X) (hCX' : MapsTo (c⁻¹ • ·) X X)
    (hInf : ∀ x ∈ X, (MulAction.orbit D x).Infinite)
    (hNF : Disjoint X (identityLocus c))
    (hNorm : ∀ d ∈ D, c*d*c⁻¹ ∈ D) :
    ∃ h : D, ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, 0 < m ∧
      let w := c^n*(h : V)*c⁻¹^n*(h : V)⁻¹
      w ∈ D ∧ Pure (w^m) ∧ Disjoint X (identityLocus (w^m)) ∧ ¬ IsOfFinOrder (w^m) := by
  classical
  let E := X ∩ activeFixed c
  have hE : E.Finite := (activeFixed_finite c).subset inter_subset_right
  obtain ⟨h,hh⟩ := finiteSet_displacement_on (H := D) (E := E) (fun x hx => hInf x hx.1) hE hE
  let a := (h : V)*c⁻¹*(h : V)⁻¹
  have ha : Pure a := hc.inv.conj _
  have hNF' : Disjoint X (identityLocus a) := by
    change Disjoint X (identityLocus ((h : V)*c⁻¹*(h : V)⁻¹))
    rw [identityLocus_conj,identityLocus_inv]
    apply Set.disjoint_left.mpr
    intro x hx hx'
    rw [mem_smul_set_iff_inv_smul_mem] at hx'
    exact Set.disjoint_left.mp hNF (hDX _ (D.inv_mem h.property) hx) hx'
  have hEa : X ∩ activeFixed a ⊆ (h : V) • E := by
    intro x hx
    rw [mem_smul_set_iff_inv_smul_mem]
    refine ⟨hDX _ (D.inv_mem h.property) hx.1,?_⟩
    have hh' := hx.2
    change x ∈ activeFixed ((h : V)*c⁻¹*(h : V)⁻¹) at hh'
    rw [activeFixed_conj,activeFixed_inv,mem_smul_set_iff_inv_smul_mem] at hh'
    exact hh'
  have hd : Disjoint (X ∩ activeFixed a) (X ∩ activeFixed c) :=
    hh.mono_left hEa
  have hIa : MapsTo (a • ·) X X ∧ MapsTo (a⁻¹ • ·) X X := by
    constructor
    · intro x hx
      change ((h : V)*c⁻¹*(h : V)⁻¹) • x ∈ X
      simp only [mul_smul]
      exact hDX _ h.property (hCX' (hDX _ (D.inv_mem h.property) hx))
    · intro x hx
      change ((h : V)*c⁻¹*(h : V)⁻¹)⁻¹ • x ∈ X
      rw [mul_inv_rev,mul_inv_rev,inv_inv,inv_inv, mul_smul,mul_smul]
      exact hDX _ h.property (hCX (hDX _ (D.inv_mem h.property) hx))
  have hP : ∀ b ∈ [a,c], Pure b := by
    intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact ha
    · exact hc
  have hI : ∀ b ∈ [a,c], MapsTo (b • ·) X X ∧ MapsTo (b⁻¹ • ·) X X := by
    intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact hIa
    · exact ⟨hCX,hCX'⟩
  have hD : ∀ b ∈ [a,c], ∀ b' ∈ [a,c], b ≠ b' →
      Disjoint (X ∩ activeFixed b) (X ∩ activeFixed b') := by
    intro b hb b' hb' hne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb hb'
    rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl
    · contradiction
    · exact hd
    · exact hd.symm
    · contradiction
  obtain ⟨N,hN⟩ := disjointEndpoint_product_neutralFree [a,c] hX hP hI
    (opposite_sign_disjoint hD) (fun x hx => ⟨c,by simp,Set.disjoint_left.mp hNF hx⟩)
  refine ⟨h,max N 1,?_⟩
  intro n hn
  obtain ⟨m,hm,hpm,hfm⟩ := hN n (le_trans (le_max_left _ _) hn)
  have he : powerProduct n [a,c] = c^n*(h : V)*c⁻¹^n*(h : V)⁻¹ := by
    simp only [powerProduct_cons,powerProduct_nil,one_mul,a]
    rw [conj_pow]; simp only [mul_assoc]
  rw [he] at hpm hfm
  refine ⟨m,hm,?_⟩
  dsimp only
  refine ⟨?_,hpm,hfm,?_⟩
  · have hconj : ∀ n : ℕ, c^n*(h : V)*(c^n)⁻¹ ∈ D := by
      intro n
      induction n with
      | zero => simpa only [pow_zero,one_mul,inv_one,mul_one] using h.property
      | succ n ih =>
        rw [pow_succ',mul_inv_rev]
        simpa [mul_assoc] using hNorm _ ih
    rw [inv_pow]
    have heq : c^n * (h : V) * (c^n)⁻¹ * (h : V)⁻¹ =
        (c^n * (h : V) * (c^n)⁻¹) * (h : V)⁻¹ := rfl
    exact D.mul_mem (hconj n) (D.inv_mem h.property)
  · apply hpm.not_isOfFinOrder_of_ne_one
    intro he
    obtain ⟨x,hx⟩ := hNE
    exact Set.disjoint_left.mp hfm hx (by rw [he]; exact (mem_identityLocus_iff_fixed_and_zero _ _).mpr (by simp))


/-- The immediate existence statement used by M6: a normalized subgroup
contains a pure, neutral-free, infinite-order element. -/
theorem normalized_exists_neutralFree (D : Subgroup V) {c : V} (hc : Pure c)
    {X : Set Cantor} (hX : IsClosed X) (hNE : X.Nonempty)
    (hDX : ∀ d ∈ D, MapsTo (d • ·) X X)
    (hCX : MapsTo (c • ·) X X) (hCX' : MapsTo (c⁻¹ • ·) X X)
    (hInf : ∀ x ∈ X, (MulAction.orbit D x).Infinite)
    (hNF : Disjoint X (identityLocus c))
    (hNorm : ∀ d ∈ D, c*d*c⁻¹ ∈ D) :
    ∃ a : D, Pure (a : V) ∧ Disjoint X (identityLocus (a : V)) ∧ ¬ IsOfFinOrder a := by
  obtain ⟨h,N,hN⟩ := normalized_neutralFree_commutators D hc hX hNE hDX hCX hCX' hInf hNF hNorm
  obtain ⟨m,_,hw,hp,hf,hi⟩ := hN N le_rfl
  let w := c^N*(h : V)*c⁻¹^N*(h : V)⁻¹
  let a : D := ⟨w^m,D.pow_mem hw m⟩
  refine ⟨a,hp,hf,?_⟩
  intro ha
  exact hi (D.subtype_injective.isOfFinOrder_iff.mpr ha)

end Trichotomy
