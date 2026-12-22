import OrbitHeights

/-! # Global endpoint dynamics for pure elements, and uniform attraction -/
namespace Trichotomy
open Set Filter Topology
open scoped Pointwise

theorem reverse_orbit (g : V) (x : Cantor) {n k : ℕ} (hk : k ≤ n) :
    g⁻¹^k • (g^n • x) = g^(n-k) • x := by
  rw [inv_pow]
  have he : g^n = g^k * g^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [he,mul_smul,inv_smul_smul]

/-- Two strict records with the same initial word give a contracting return in reverse. -/
theorem SourceBound.record_contracting_return {g : V} {L : ℕ} (h : SourceBound g⁻¹ L)
    {x : Cantor} {s t : ℕ} (hst : s < t)
    (ht : ∀ k < t, height g x t < height g x k)
    (he : initialWord (g^s • x) L = initialWord (g^t • x) L) :
    ∃ v : Word, v ≠ [] ∧ Branch (g⁻¹^(t-s)) (initialWord (g^t • x) L)
      (initialWord (g^t • x) L ++ v) := by
  obtain ⟨v,hv,hlen⟩ := h.record_reverse ht (show t-s ≤ t by omega)
  rw [Nat.sub_sub_self hst.le] at hlen
  let u := initialWord (g^t • x) L
  have hx : g^s • x ∈ PiNat.wordCylinder u := by dsimp [u]; rw [← he]; exact mem_prefix _ _
  have hxv := hv.smul_mem (mem_prefix (g^t • x) L)
  rw [reverse_orbit g x (show t-s ≤ t by omega),Nat.sub_sub_self hst.le] at hxv
  have hl : u.length < v.length := by
    have := ht s hst
    simp only [u,prefix_length]
    omega
  have hpre : u <+: v := by
    rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hx hxv with hh | hh
    · exact hh
    · exact False.elim (by have := hh.length_le; omega)
  obtain ⟨r,hr⟩ := hpre
  refine ⟨r,?_,hr ▸ hv⟩
  rintro rfl
  simp at hr
  have := congrArg List.length hr
  omega

/-- The unbounded-below height case of Lemma 2.1: x is periodic, and its
total height over a period is negative. The finite orbit of the fixed ray of a
reverse contraction intersects arbitrarily small cylinders containing x. -/
theorem periodic_of_unbounded_height {g : V} {x : Cantor}
    (hb : ¬ ∃ b : ℤ, ∀ n : ℕ, b ≤ height g x n) :
    ∃ d : ℕ, 0 < d ∧ g^d • x = x ∧ height g x d < 0 := by
  obtain ⟨L,_,_,hi⟩ := exists_common_sourceBound g
  obtain ⟨w,hw,hr⟩ := unbounded_records_same_prefix L hb
  obtain ⟨s,hs,hsr,hse⟩ := hr 0
  obtain ⟨t,ht,htr,hte⟩ := hr (height g x s)
  have hst : s < t := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with he | hlt
    · subst t; omega
    · have := hsr t hlt
      omega
  have he := hse.trans hte.symm
  obtain ⟨v,hv,hbr⟩ := hi.record_contracting_return hst htr he
  rw [hte] at hbr
  obtain ⟨q,hqw,hqfix,_⟩ := hbr.exists_fixed_extension hv
  let d := t-s
  have hd : 0 < d := by omega
  let F : Set Cantor := Set.range (fun i : Fin d => g⁻¹^(i : ℕ) • q)
  have hF : F.Finite := Set.finite_range _
  have hnF (n : ℕ) : g⁻¹^n • q ∈ F := by
    refine ⟨⟨n % d, Nat.mod_lt n hd⟩,?_⟩
    change g⁻¹^(n%d) • q = g⁻¹^n • q
    conv_rhs => rw [← Nat.mod_add_div n d, pow_add, mul_smul, pow_mul,
      pow_smul_of_fixed hqfix]
  have hxF : x ∈ F := by
    by_contra hx
    obtain ⟨k,hk⟩ := PiNat.exists_disjoint_cylinder hF.isClosed hx
    obtain ⟨n,hn,hnr,hne⟩ := hr (-(k : ℤ)-1)
    obtain ⟨a,ha,hlen⟩ := hi.record_reverse hnr (show n ≤ n by rfl)
    rw [Nat.sub_self,height_zero] at hlen
    rw [hne] at ha
    have hqn : g⁻¹^n • q ∈ PiNat.wordCylinder a := ha.smul_mem hqw
    have hxn : x ∈ PiNat.wordCylinder a := by
      have hh := ha.smul_mem (show g^n • x ∈ PiNat.wordCylinder w by rw [← hne]; exact mem_prefix _ _)
      rwa [reverse_orbit g x (show n ≤ n by rfl),Nat.sub_self,pow_zero,one_smul] at hh
    rw [← PiNat.cylinder_eq_wordCylinder hxn] at hqn
    exact Set.disjoint_left.mp hk (hnF n) (PiNat.cylinder_anti x (by omega : k ≤ a.length) hqn)
  obtain ⟨i,hi⟩ := hxF
  have hxinv : g⁻¹^d • x = x := by
    rw [← hi,← mul_smul,← pow_add,Nat.add_comm,pow_add,mul_smul,hqfix]
  have hxp : g^d • x = x := by simpa only [inv_inv] using inverse_pow_fixed hxinv
  refine ⟨d,hd,hxp,?_⟩
  by_contra! hnonneg
  exact hb (periodic_height_bounded hd hxp hnonneg)

/-- In particular, for a pure element the unbounded-below case forces a fixed ray. -/
theorem Pure.fixed_of_unbounded_height {g : V} (h : Pure g) {x : Cantor}
    (hb : ¬ ∃ b : ℤ, ∀ n : ℕ, b ≤ height g x n) : g • x = x := by
  obtain ⟨d,hd,hf,_⟩ := periodic_of_unbounded_height hb
  exact h x d hd hf

/-- Any forward entrance into a strict trapping branch of g implies convergence to
its fixed ray under the whole forward orbit. -/
theorem tendsto_of_entrance {g : V} {u v : Word} {x q : Cantor} {i : ℕ}
    (h : Branch g u (u ++ v)) (hv : v ≠ []) (hx : g^i • x ∈ PiNat.wordCylinder u)
    (hq : q ∈ PiNat.wordCylinder u) (hf : g • q = q) :
    Tendsto (fun n : ℕ => g^n • x) atTop (𝓝 q) := by
  apply tendsto_of_eventually_mem_cylinder
  intro k
  obtain ⟨N,hN⟩ := h.eventually_mem_cylinder hv hx hq hf k
  refine ⟨N+i,?_⟩
  intro n hn
  have hh := hN (n-i) (by omega)
  rwa [← mul_smul, ← pow_add, Nat.sub_add_cancel (by omega : i ≤ n)] at hh

/-- A nonfixed pure orbit tends forward to a sink. -/
theorem Pure.forward_limit_of_nonfixed {g : V} (h : Pure g) {x : Cantor}
    (hx : g • x ≠ x) :
    ∃ q ∈ sinks g, Tendsto (fun n : ℕ => g^n • x) atTop (𝓝 q) := by
  have hb : ∃ b : ℤ, ∀ n : ℕ, b ≤ height g x n := by
    by_contra hh
    exact hx (h.fixed_of_unbounded_height hh)
  obtain ⟨L,_,hg,_⟩ := exists_common_sourceBound g
  obtain ⟨s,d,u,v,hd,hv,hs,hbr⟩ := hg.forward_return_of_bounded
    (fun n hn hf => hx (h x n hn hf)) hb
  obtain ⟨q,hq,hf,hdisp⟩ := hbr.exists_fixed_extension hv
  have hqfix := h q d hd hf
  have hqpos : 0 < displacement g q := by
    rw [displacement_pow_of_fixed hqfix] at hdisp
    exact (mul_pos_iff_of_pos_left (show 0 < (d : ℤ) by exact_mod_cast hd)).mp hdisp
  have hqs : q ∈ sinks g := ⟨hqfix,hqpos⟩
  obtain ⟨a,b,_,hqa,hb,htrap⟩ := sink_trapping hqs 0
  obtain ⟨N,hN⟩ := hbr.eventually_mem_cylinder hv hs hq hf a.length
  have hentr := hN N le_rfl
  rw [PiNat.cylinder_eq_wordCylinder hqa, ← pow_mul, ← mul_smul, ← pow_add] at hentr
  exact ⟨q,hqs,tendsto_of_entrance htrap hb hentr hqa hqfix⟩

/-- Lemma 2.1: every active ray other than a source tends forward to a sink. -/
theorem Pure.forward_limit {g : V} (h : Pure g) {x : Cantor}
    (hx : x ∉ identityLocus g) (hs : x ∉ sources g) :
    ∃ q ∈ sinks g, Tendsto (fun n : ℕ => g^n • x) atTop (𝓝 q) := by
  by_cases hf : g • x = x
  · have hh : x ∈ activeFixed g := ⟨hf,hx⟩
    rw [activeFixed_eq] at hh
    have hq : x ∈ sinks g := hh.resolve_right hs
    refine ⟨x,hq,?_⟩
    simpa only [pow_smul_of_fixed hf] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
  · exact h.forward_limit_of_nonfixed hf

/-- The backward half of Lemma 2.1. -/
theorem Pure.backward_limit {g : V} (h : Pure g) {x : Cantor}
    (hx : x ∉ identityLocus g) (hs : x ∉ sinks g) :
    ∃ q ∈ sources g, Tendsto (fun n : ℕ => g⁻¹^n • x) atTop (𝓝 q) := by
  simpa only [identityLocus_inv,sources_inv,sinks_inv] using
    h.inv.forward_limit (x := x) (by simpa only [identityLocus_inv] using hx)
      (by simpa only [sources_inv] using hs)

/-- Uniform attraction into an arbitrary open forward-invariant union of traps.
Each point of Q must have its forward limit in B. -/
theorem uniform_entrance_of_limits {g : V} {Q B : Set Cantor}
    (hB : IsOpen B) (hg : MapsTo (fun x => g • x) B B)
    (hQ : IsCompact Q)
    (hlim : ∀ x ∈ Q, ∃ q ∈ B, Tendsto (fun n : ℕ => g^n • x) atTop (𝓝 q)) :
    ∃ N : ℕ, ∀ x ∈ Q, g^N • x ∈ B := by
  apply basin_uniform_entrance hB hg hQ
  intro x hx
  obtain ⟨q,hq,hT⟩ := hlim x hx
  have hE := hT.eventually (hB.mem_nhds hq)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hE
  exact Set.mem_iUnion.mpr ⟨N,hN N le_rfl⟩

/-- Lemma 2.2, multitrapping formulation: an arbitrary open invariant neighborhood
of all the sinks is entered uniformly from every compact active set avoiding sources. -/
theorem Pure.uniform_entrance {g : V} (h : Pure g) {Q B : Set Cantor}
    (hQ : IsCompact Q) (hactive : Q ⊆ (identityLocus g)ᶜ)
    (hnoSources : Disjoint Q (sources g)) (hB : IsOpen B)
    (hg : MapsTo (fun x => g • x) B B) (hS : sinks g ⊆ B) :
    ∃ N : ℕ, ∀ x ∈ Q, g^N • x ∈ B := by
  apply uniform_entrance_of_limits hB hg hQ
  intro x hx
  obtain ⟨q,hq,hlim⟩ := h.forward_limit (hactive hx)
    (fun hs => Set.disjoint_left.mp hnoSources hx hs)
  exact ⟨q,hS hq,hlim⟩

/-- Both signs occur in any infinite closed invariant neutral-free set of a pure element. -/
theorem Pure.both_signs {g : V} (h : Pure g) {Y : Set Cantor}
    (hY : IsClosed Y) (hinf : Y.Infinite)
    (hInv : MapsTo (fun x => g • x) Y Y) (hInv' : MapsTo (fun x => g⁻¹ • x) Y Y)
    (hneut : Disjoint Y (identityLocus g)) :
    (Y ∩ sinks g).Nonempty ∧ (Y ∩ sources g).Nonempty := by
  obtain ⟨x,hx,hx'⟩ := hinf.exists_notMem_finite (activeFixed_finite g)
  have hxn := fun hh => Set.disjoint_left.mp hneut hx hh
  have hxf : g • x ≠ x := fun hf => hx' ⟨hf,hxn⟩
  obtain ⟨a,ha,hlim⟩ := h.forward_limit_of_nonfixed hxf
  have hxf' : g⁻¹ • x ≠ x := by
    intro hh
    exact hxf (by simpa using inverse_pow_fixed (g := g⁻¹) (n := 1) (by simpa using hh))
  obtain ⟨b,hb,hlim'⟩ := h.inv.forward_limit_of_nonfixed hxf'
  refine ⟨⟨a,?_,ha⟩,⟨b,?_,by simpa only [sinks_inv] using hb⟩⟩
  · exact hY.mem_of_tendsto hlim (Eventually.of_forall fun n => mapsTo_pow hInv n hx)
  · exact hY.mem_of_tendsto hlim' (Eventually.of_forall fun n => mapsTo_pow hInv' n hx)

end Trichotomy
