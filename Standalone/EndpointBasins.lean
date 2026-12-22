import NeutralFreeProducts

namespace Trichotomy
open Set Filter
open scoped Pointwise Topology

/-- The full ambient basin of a specified sink. -/
def pointBasin (f : V) (q : Cantor) : Set Cantor :=
  {x | Tendsto (fun n : ℕ => f^n • x) atTop (𝓝 q)}

theorem mem_pointBasin_self {f : V} {q : Cantor} (hq : q ∈ sinks f) :
    q ∈ pointBasin f q := by
  simpa only [pointBasin,mem_ofPred_eq,pow_smul_of_fixed hq.1] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => q) atTop (𝓝 q))

theorem pointBasin_eq_basin {f : V} {q : Cantor} {u v : Word}
    (hbr : Branch f u (u++v)) (hv : v ≠ []) (hq : q ∈ PiNat.wordCylinder u)
    (hf : f • q = q) :
    pointBasin f q = basin f (PiNat.wordCylinder u) := by
  ext x
  constructor
  · intro hx
    have hh := hx.eventually_mem ((PiNat.isOpen_wordCylinder u).mem_nhds hq)
    obtain ⟨n,hn⟩ := hh.exists
    exact mem_iUnion.mpr ⟨n,hn⟩
  · intro hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact tendsto_of_entrance hbr hv hn hq hf

theorem isOpen_pointBasin {f : V} {q : Cantor} (hq : q ∈ sinks f) :
    IsOpen (pointBasin f q) := by
  obtain ⟨u,v,_,hqu,hv,hbr⟩ := sink_trapping hq 0
  rw [pointBasin_eq_basin hbr hv hqu hq.1]
  exact isOpen_basin (PiNat.isOpen_wordCylinder u)

theorem pointBasin_disjoint_sources {f : V} {q : Cantor} (hq : q ∈ sinks f) :
    Disjoint (pointBasin f q) (sources f) := by
  rw [Set.disjoint_left]
  intro x hx hs
  have ht : Tendsto (fun n : ℕ => f^n • x) atTop (𝓝 x) := by
    simpa only [pow_smul_of_fixed hs.1] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
  have he : x = q := tendsto_nhds_unique ht hx
  subst x
  exact (not_lt_of_ge hq.2.le) hs.2

/-- Uniform entrance, arbitrarily positive ambient displacement, and arbitrarily
small ambient Lipschitz bound on a compact subset of a point basin. -/
theorem pointBasin_uniform {f : V} {q : Cantor} (hq : q ∈ sinks f)
    {Q B : Set Cantor} (hQ : IsCompact Q) (hsub : Q ⊆ pointBasin f q)
    (hB : IsOpen B) (hqB : q ∈ B) (D : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      MapsTo (f^n • ·) Q B ∧ (∀ x ∈ Q, D ≤ displacement (f^n) x) ∧
        LipBound (f^n) Q ε := by
  obtain ⟨u,v,hqu,huB,hv,hbr⟩ := sink_trap_inside hq hB hqB
  have hb : Q ⊆ basin f (PiNat.wordCylinder u) := by
    rw [← pointBasin_eq_basin hbr hv hqu hq.1]
    exact hsub
  obtain ⟨ρ,N,hρ,hρ1,hN,hL⟩ := hbr.uniform_lipOn_contraction hv hQ hb
  obtain ⟨C,hC⟩ := exists_tableBound (f^N)
  have ht : Tendsto (fun n : ℕ => ρ^(n-N) * lipOn (f^N) Q) atTop (𝓝 (0 : ℝ)) := by
    have hsub : Tendsto (fun n : ℕ => n-N) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (b+N)] with n hn
      omega
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1).comp hsub
    simpa using hp.mul_const (lipOn (f^N) Q)
  have hsmall := ht.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop (N+C+D.natAbs+1),hsmall] with n hn hsm
  have hle : N ≤ n := by omega
  have htrap := mapsTo_pow_of_ge hbr.extension_mapsTo hN hle
  refine ⟨fun x hx => huB (htrap hx),?_,?_⟩
  · intro x hx
    have hd := displacement_pow_lower hbr.extension_mapsTo
      (hbr.displacement_pos_on_trap hv) (n-N) (f^N • x) (hN x hx)
    have hc := (hC.displacement_bounds x).1
    rw [← Nat.sub_add_cancel hle,pow_add,displacement_mul]
    omega
  · intro x hx y hy
    refine (lipOn_bound (f^n) Q x hx y hy).trans ?_
    have hle' : lipOn (f^n) Q ≤ ε := (hL n hle).trans (le_of_lt hsm)
    exact mul_le_mul_of_nonneg_right hle' (cantorDist_nonneg _ _)

/-- A finite collection of distinct centers in prescribed open sets admits
pairwise disjoint ambient cylinder neighborhoods. -/
theorem finite_disjoint_cylinders {ι : Type*} [Finite ι] (p : ι → Cantor)
    (hp : Function.Injective p) (O : ι → Set Cantor)
    (hO : ∀ i, IsOpen (O i)) (hpO : ∀ i, p i ∈ O i) :
    ∃ u : ι → Word, (∀ i, p i ∈ PiNat.wordCylinder (u i)) ∧
      (∀ i, PiNat.wordCylinder (u i) ⊆ O i) ∧
      Pairwise (fun i j => Disjoint (PiNat.wordCylinder (u i)) (PiNat.wordCylinder (u j))) := by
  classical
  let S (i : ι) := O i \ p '' {j : ι | j ≠ i}
  have hs : ∀ i, IsOpen (S i) := fun i =>
    (hO i).sdiff ((Set.toFinite _).image p).isClosed
  have hps : ∀ i, p i ∈ S i := by
    intro i
    refine ⟨hpO i,?_⟩
    rintro ⟨j,hj,he⟩
    exact hj (hp he)
  have hex : ∀ i, ∃ u : Word, p i ∈ PiNat.wordCylinder u ∧ PiNat.wordCylinder u ⊆ S i := by
    intro i
    obtain ⟨B,⟨y,k,rfl⟩,hmem,hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open (hps i) (hs i)
    exact ⟨initialWord y k,by simpa [initialWord,PiNat.wordCylinder_reverse_res] using hmem,
      by simpa [initialWord,PiNat.wordCylinder_reverse_res] using hsub⟩
  choose u hu hsub using hex
  refine ⟨u,hu,fun i x hx => (hsub i hx).1,?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hxi hxj with h | h
  · exact (hsub i (h.wordCylinder_subset (hu j))).2 ⟨j,hij.symm,rfl⟩
  · exact (hsub j (h.wordCylinder_subset (hu i))).2 ⟨i,hij,rfl⟩

end Trichotomy
