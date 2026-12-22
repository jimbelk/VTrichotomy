import DeletionMinimality

namespace Trichotomy
open Set Filter
open scoped Pointwise Topology

theorem identityLocus_subset_pow (g : V) (m : ℕ) :
    identityLocus g ⊆ identityLocus (g^m) :=
  identityLocus_of_open_fix (isClopen_identityLocus g).isOpen
    (fun _ hx => pow_smul_of_fixed (smul_eq_of_mem_identityLocus hx) m)

/-- If k is the identity near x and g x, the two compositions agree near x. -/
theorem commDiff_identity_of_right {g k : V} {x : Cantor}
    (hx : x ∈ identityLocus k) (hgx : g • x ∈ identityLocus k) :
    x ∈ identityLocus ((k*g)⁻¹*(g*k)) := by
  apply identityLocus_of_open_fix
    (U := identityLocus k ∩ (g • ·) ⁻¹' identityLocus k)
    ((isClopen_identityLocus k).isOpen.inter ((isClopen_identityLocus k).isOpen.preimage (continuous_action g)))
    _ ⟨hx,hgx⟩
  intro y hy
  rw [mul_smul,mul_smul,smul_eq_of_mem_identityLocus hy.1]
  have he : (k*g) • y = g • y := by
    rw [mul_smul]
    exact smul_eq_of_mem_identityLocus hy.2
  rw [← he,inv_smul_smul]

/-- Symmetric version, with g the identity near x and k x. -/
theorem commDiff_identity_of_left {g k : V} {x : Cantor}
    (hx : x ∈ identityLocus g) (hkx : k • x ∈ identityLocus g) :
    x ∈ identityLocus ((k*g)⁻¹*(g*k)) := by
  have hh := commDiff_identity_of_right (g := k) hx hkx
  rw [← identityLocus_inv] at hh
  convert hh using 2; group

theorem deletion_inter_eq {G : Subgroup V} {ι : Type*} (T : ι → Cantor)
    {i j : ι} (hij : i ≠ j) :
    deletion G T i ⊓ deletion G T j = ambientTupleKernel G T := by
  ext g
  rw [Subgroup.mem_inf,mem_deletion,mem_deletion,mem_ambientTupleKernel]
  constructor
  · rintro ⟨⟨hg,hi⟩,⟨_,hj⟩⟩
    refine ⟨hg,fun k => ?_⟩
    by_cases hk : k = i
    · exact hj k (hk ▸ hij)
    · exact hi k hk
  · rintro ⟨hg,hh⟩
    exact ⟨⟨hg,fun k _ => hh k⟩,⟨hg,fun k _ => hh k⟩⟩

/-- Commuting infinite-order elements in two distinct deletion subgroups
generate Z² if the joint kernel is finite. -/
theorem embedsZ2_of_deletion_commute {G : Subgroup V} {ι : Type*} {T : ι → Cantor}
    {i j : ι} (hij : i ≠ j) (hK : Finite (ambientTupleKernel G T))
    {g k : V} (hg : g ∈ deletion G T i) (hk : k ∈ deletion G T j)
    (hgo : ¬ IsOfFinOrder g) (hko : ¬ IsOfFinOrder k) (hcom : Commute g k) :
    EmbedsIn Z2 G := by
  let a : G := ⟨g,deletion_le G T i hg⟩
  let b : G := ⟨k,deletion_le G T j hk⟩
  apply embedsZ2_of_commuting_relation (show Commute a b from Subtype.ext hcom.eq)
  intro m n he
  have he' : g^m*k^n = 1 := congrArg Subtype.val he
  have heq : g^m = k^(-n) := by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left he'
  have hmem : g^m ∈ ambientTupleKernel G T := by
    rw [← deletion_inter_eq T hij]
    exact ⟨(deletion G T i).zpow_mem hg _,heq ▸ (deletion G T j).zpow_mem hk _⟩
  let w : ambientTupleKernel G T := ⟨g^m,hmem⟩
  let _ := hK
  obtain ⟨N,hN,heN⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite w)
  have heN' : (g^m)^N = 1 := congrArg Subtype.val heN
  have hz : g^(m*(N : ℤ)) = 1 := by rwa [zpow_mul,zpow_natCast]
  have hm := zpow_eq_one_of_infinite_iff hgo |>.mp hz
  have hm' : m = 0 := (mul_eq_zero.mp hm).resolve_right (by exact_mod_cast hN.ne')
  subst m
  exact ⟨rfl,zpow_eq_one_of_infinite_iff hko |>.mp (by simpa using he')⟩

/-- The finite-kernel pigeonhole argument, with all commutators up to
card(K) in K. No choice of a uniform bound on the order of K is needed. -/
theorem embedsZ2_of_many_commDiff {G : Subgroup V} {ι : Type*} {T : ι → Cantor}
    {i j : ι} (hij : i ≠ j) (hK : Finite (ambientTupleKernel G T))
    {g k : V} (hg : g ∈ deletion G T i) (hk : k ∈ deletion G T j)
    (hgo : ¬ IsOfFinOrder g) (hko : ¬ IsOfFinOrder k)
    (hQ : ∀ m ≤ Nat.card (ambientTupleKernel G T),
      (k^m*g)⁻¹*(g*k^m) ∈ ambientTupleKernel G T) :
    EmbedsIn Z2 G := by
  classical
  let K := ambientTupleKernel G T
  let _ : Finite K := hK
  let Q : Fin (Nat.card K+1) → K := fun m => ⟨(k^m.val*g)⁻¹*(g*k^m.val),hQ m (by change m.val ≤ Nat.card K; omega)⟩
  have hn : ¬ Function.Injective Q := by
    intro hi
    have hh := Nat.card_le_card_of_injective Q hi
    rw [Nat.card_fin] at hh
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨p,q,he,hne⟩ := hn
  have key (s t : Fin (Nat.card K+1)) (hst : s.val < t.val) (hst' : Q s = Q t) :
      EmbedsIn Z2 G := by
    have hst'' : (k^s.val*g)⁻¹*(g*k^s.val) = (k^t.val*g)⁻¹*(g*k^t.val) :=
      congrArg Subtype.val hst'
    have hrel : k^t.val*(k^s.val)⁻¹*g = g*(k^t.val*(k^s.val)⁻¹) := by
      calc
        k^t.val*(k^s.val)⁻¹*g = k^t.val*g*((k^s.val*g)⁻¹*(g*k^s.val))*(k^s.val)⁻¹ := by group
        _ = k^t.val*g*((k^t.val*g)⁻¹*(g*k^t.val))*(k^s.val)⁻¹ := by rw [hst'']
        _ = g*(k^t.val*(k^s.val)⁻¹) := by group
    have hepow : k^t.val*(k^s.val)⁻¹ = k^(t.val-s.val) := by
      conv_lhs => rw [← Nat.sub_add_cancel hst.le,pow_add]
      group
    rw [hepow] at hrel
    exact embedsZ2_of_deletion_commute hij hK hg ((deletion G T j).pow_mem hk _)
      hgo (fun h => (show t.val-s.val ≠ 0 by omega) ((isOfFinOrder_pow.mp h).resolve_left hko)) hrel.symm
  have hpq : p.val ≠ q.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hpq with hl | hl
  · exact key p q hl he
  · exact key q p hl he.symm

/-- A fixed endpoint pair and opposite-basin returns give the many
commutators in the finite joint kernel. -/
theorem embedsZ2_of_opposite_returns {G : Subgroup V} {ι : Type*} [Finite ι] [DecidableEq ι]
    {T : ι → Cantor} {i j : ι} (hij : i ≠ j)
    (hK : Finite (ambientTupleKernel G T))
    {c : V} (hc : c ∈ G) (hfix : ∀ l, c • T l = T l)
    {g h : V} (hg : g ∈ deletion G T i) (hh : h ∈ deletion G T j)
    (hgo : ¬ IsOfFinOrder g) (hho : ¬ IsOfFinOrder h)
    (hgf : g • T i ∈ pointBasin c (T i))
    (hhf : ∀ m : ℕ, 0 < m → h^m • T j ∈ pointBasin c⁻¹ (T j)) :
    EmbedsIn Z2 G := by
  classical
  let K := ambientTupleKernel G T
  let b := Nat.card K
  have hiI : T i ∈ identityLocus h := (mem_deletion.mp hh).2 i hij
  have hjI : T j ∈ identityLocus g := (mem_deletion.mp hg).2 j (Ne.symm hij)
  have hevent : ∀ᶠ n : ℕ in atTop, c^n • (g • T i) ∈ identityLocus h :=
    hgf.eventually_mem ((isClopen_identityLocus h).isOpen.mem_nhds hiI)
  have hlim (m : ℕ) : Tendsto (fun n : ℕ => c⁻¹^n • (h^m • T j)) atTop (𝓝 (T j)) := by
    by_cases hm : m = 0
    · subst m
      simpa only [pow_zero,one_smul,pow_smul_of_fixed (inv_fixed (hfix j))] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => T j) atTop (𝓝 (T j)))
    · exact hhf m (Nat.pos_of_ne_zero hm)
  have hevent' : ∀ᶠ n : ℕ in atTop, ∀ m : Fin (b+1),
      c⁻¹^n • (h^m.val • T j) ∈ identityLocus g :=
    eventually_all.mpr fun m => (hlim m).eventually_mem ((isClopen_identityLocus g).isOpen.mem_nhds hjI)
  obtain ⟨n,hn,hn'⟩ := (hevent.and hevent').exists
  let k := c⁻¹^n*h*c^n
  have hc' : c⁻¹^n ∈ G := G.pow_mem (G.inv_mem hc) _
  have hfix' (l : ι) : c⁻¹^n • T l = T l := pow_smul_of_fixed (inv_fixed (hfix l)) _
  have hk : k ∈ deletion G T j := by
    simpa only [k,inv_pow,inv_inv] using deletion_conj_mem hc' hfix' hh
  have hpow (m : ℕ) : k^m = c⁻¹^n*h^m*c^n := by
    simpa only [k,inv_pow,inv_inv] using (conj_pow (a := c⁻¹^n) (b := h) (i := m))
  have hko : ¬ IsOfFinOrder k := by
    intro ho
    obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ho
    apply hho
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,?_⟩
    rw [hpow m] at he
    have hx := congrArg (fun w : V => c^n*w*c⁻¹^n) he
    rw [inv_pow] at hx
    simpa [mul_assoc] using hx
  apply embedsZ2_of_many_commDiff hij hK hg hk hgo hko
  intro m hm
  have hkm := (deletion G T j).pow_mem hk m
  have hgi : g • T i ∈ identityLocus (k^m) := by
    have he : k^m = (c^n)⁻¹ * h^m * ((c^n)⁻¹)⁻¹ := by rw [hpow,inv_pow,inv_inv]
    rw [he,identityLocus_conj,Set.mem_smul_set_iff_inv_smul_mem,inv_inv]
    exact identityLocus_subset_pow h m hn
  have hkj : k^m • T j ∈ identityLocus g := by
    rw [hpow,mul_smul,mul_smul,pow_smul_of_fixed (hfix j)]
    exact hn' ⟨m,by change m < Nat.card (ambientTupleKernel G T)+1; omega⟩
  apply mem_ambientTupleKernel.mpr
  refine ⟨G.mul_mem (G.inv_mem (G.mul_mem (deletion_le G T j hkm) (deletion_le G T i hg)))
      (G.mul_mem (deletion_le G T i hg) (deletion_le G T j hkm)),?_⟩
  intro l
  by_cases hl : l = i
  · subst l
    exact commDiff_identity_of_right ((mem_deletion.mp hkm).2 i hij) hgi
  · by_cases hl' : l = j
    · subst l
      exact commDiff_identity_of_left hjI hkj
    · have hI := (mem_deletion.mp hkm).2 l hl'
      exact commDiff_identity_of_right hI (by rw [smul_eq_of_mem_identityLocus ((mem_deletion.mp hg).2 l hl)]; exact hI)

end Trichotomy
