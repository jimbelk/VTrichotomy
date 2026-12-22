import M10Ray
import M10Obstructions

namespace Trichotomy.Algorithm
open Set

def region (W : List Word) : Set Cantor := {x | ∃ u ∈ W, x ∈ PiNat.wordCylinder u}

theorem clopen_region (W : List Word) : IsClopen (region W) := by
  induction W with
  | nil => simpa [region] using (isClopen_empty : IsClopen (∅ : Set Cantor))
  | cons p W ih =>
    have he : region (p::W) = PiNat.wordCylinder p ∪ region W := by
      ext x
      simp [region,or_and_right,exists_or]
    rw [he]
    exact (PiNat.isClopen_wordCylinder _).union ih

theorem region_complete {U : Set Cantor} (h : IsClopen U) : ∃ W, region W = U := by
  classical
  have hex (x : U) : ∃ u : Word, x.val ∈ PiNat.wordCylinder u ∧ PiNat.wordCylinder u ⊆ U := by
    obtain ⟨B,⟨y,k,rfl⟩,hx,hs⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open x.property h.isOpen
    exact ⟨initialWord y k,by simpa [initialWord,PiNat.wordCylinder_reverse_res] using hx,
      by simpa [initialWord,PiNat.wordCylinder_reverse_res] using hs⟩
  choose u hu hv using hex
  obtain ⟨t,ht⟩ := h.isClosed.isCompact.elim_finite_subcover
    (fun x => PiNat.wordCylinder (u x)) (fun _ => (PiNat.isClopen_wordCylinder _).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu _⟩)
  refine ⟨t.toList.map u,Subset.antisymm ?_ ?_⟩
  · rintro x ⟨p,hp,hx⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact hv i hx
  · intro x hx
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨_,List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩,hu⟩

def hits (W : List Word) (p : Word) : Prop := ∃ w ∈ W, w <+: p
instance (W : List Word) (p : Word) : Decidable (hits W p) := by unfold hits; infer_instance

theorem comparable_prefix {p q : Word} {x : Cantor} (hp : x ∈ PiNat.wordCylinder p)
    (hq : x ∈ PiNat.wordCylinder q) (hl : p.length ≤ q.length) : p <+: q := by
  rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hp hq with h | h
  · exact h
  · rw [h.eq_of_length_le hl]

theorem hits_iff {W : List Word} {p : Word} {x : Cantor} (hx : x ∈ PiNat.wordCylinder p)
    (hl : ∀ w ∈ W, w.length ≤ p.length) : hits W p ↔ x ∈ region W := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨w,hw,h.wordCylinder_subset hx⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨w,hw,comparable_prefix h hx (hl w hw)⟩

def target (r : Word × Word) (p : Word) := r.2 ++ p.drop r.1.length

theorem refinement {A : Table} {g : V} (ha : Represents A g) {r : Word × Word}
    (hr : r ∈ A) {p : Word} (hp : r.1 <+: p) : Branch g p (target r p) := by
  have he := (ha.row _ _ hr).refine (p.drop r.1.length)
  rw [prefix_drop hp] at he
  exact he

theorem identity_row {a : V} {p q : Word} (h : Branch a p q) {x : Cantor}
    (hx : x ∈ PiNat.wordCylinder p) : x ∈ identityLocus a ↔ p = q := by
  constructor
  · intro hi
    have hz := displacement_eq_zero_of_mem_identityLocus hi
    rw [h.displacement_eq hx,branchChange] at hz
    have hy := h.smul_mem hx
    rw [smul_eq_of_mem_identityLocus hi] at hy
    exact (comparable_prefix hx hy (by omega)).eq_of_length_le (by omega)
  · rintro rfl; exact h.mem_identityLocus hx

def trapTest (A B : Table) (W : List Word) (k : ℕ) : Prop :=
  isId A = false ∧ (∀ w ∈ W, w.length ≤ k) ∧
  ∀ p ∈ short k, p.length = k →
    ∃ r ∈ A, r.1 <+: p ∧ ∃ t ∈ B, t.1 <+: p ∧
      (hits W p → p = target r p) ∧
      (hits W p ∨ p ≠ target r p → hits W (target t p))

instance (A B : Table) (W : List Word) (k : ℕ) : Decidable (trapTest A B W k) := by
  unfold trapTest
  infer_instance

variable {A B : Table} {a b : V} {W : List Word} {k : ℕ}

theorem trap_sound (ha : Represents A a) (hb : Represents B b) (h : trapTest A B W k) :
    TrapWitness a b (region W) := by
  obtain ⟨hn,hw,ht⟩ := h
  have hh (x : Cantor) :
      (x ∈ region W → x ∈ identityLocus a) ∧
      (x ∈ region W ∨ x ∉ identityLocus a → b • x ∈ region W) := by
    let p := initialWord x k
    have hl : p.length = k := prefix_length x k
    have hx : x ∈ PiNat.wordCylinder p := mem_prefix _ _
    obtain ⟨r,hr,hp,t,ht',hq,hi,hm⟩ := ht p (mem_short.mpr hl.le) hl
    have hw' := hits_iff (W := W) hx (by rwa [hl])
    have he := identity_row (refinement ha hr hp) hx
    refine ⟨fun h => he.mpr (hi (hw'.mpr h)),fun h => ?_⟩
    obtain ⟨u,hu,hs⟩ := hm (by rwa [hw',ne_eq,← he])
    exact ⟨u,hu,hs.wordCylinder_subset ((refinement hb ht' hq).smul_mem hx)⟩
  exact ⟨fun he => by simp [ha.isId_iff.mpr he] at hn,clopen_region W,
    disjoint_left.mpr (fun x hx hy => (hh x).1 hy hx),fun x hx => (hh x).2 (.inr
      (fun he => he hx)),fun x hx => (hh x).2 (.inl hx)⟩

theorem trap_complete (ha : Represents A a) (hb : Represents B b)
    (h : TrapWitness a b (region W)) : ∃ k, trapTest A B W k := by
  obtain ⟨hn,_,hd,hs,ht⟩ := h
  obtain ⟨l,hl⟩ := (W.finite_toSet.image List.length).exists_le
  obtain ⟨m,hm⟩ := (A.finite_toSet.image (fun r => r.1.length)).exists_le
  obtain ⟨n,hk⟩ := (B.finite_toSet.image (fun r => r.1.length)).exists_le
  have hw (w : Word) (h : w ∈ W) : w.length ≤ l := hl _ ⟨w,h,rfl⟩
  refine ⟨l+m+n,by cases hh : isId A with | false => rfl | true => exact (hn (ha.isId_iff.mp hh)).elim,fun w h => by have := hw w h; omega,?_⟩
  intro p _ hlen
  obtain ⟨x,hx⟩ := PiNat.wordCylinder_nonempty p
  obtain ⟨u,v,hr,hu⟩ := ha.total x
  obtain ⟨s,t,hr',hs'⟩ := hb.total x
  have hu' : u.length ≤ m := hm _ ⟨_,hr,rfl⟩
  have hs'' : s.length ≤ n := hk _ ⟨_,hr',rfl⟩
  have hp := comparable_prefix hu hx (by omega)
  have hq := comparable_prefix hs' hx (by omega)
  have he := identity_row (refinement ha hr hp) hx
  have hw' := hits_iff (W := W) hx (fun w h => by have := hw w h; omega)
  have hy := (refinement hb hr' hq).smul_mem hx
  have hlen' : l ≤ (target (s,t) p).length := by simp [target]; omega
  refine ⟨_,hr,hp,_,hr',hq,fun h => he.mp (fun h' => disjoint_left.mp hd h' (hw'.mp h)),?_⟩
  intro h
  apply (hits_iff hy (fun w h => (hw w h).trans hlen')).mpr
  rcases h with h | h
  · exact ht (hw'.mp h)
  · exact hs (by by_contra hn'; exact h (he.mp hn'))

end Trichotomy.Algorithm
