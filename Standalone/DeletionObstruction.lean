import TupleDynamics

namespace Trichotomy
open Set Filter
open scoped Pointwise Topology

/-- An automorphism of an infinite cyclic group fixes an infinite-order
generator after being applied twice. -/
theorem infinite_cyclic_aut_square {H : Type*} [Group H] [Infinite H] [IsCyclic H]
    (e : H ≃* H) : ∃ v : H, ¬ IsOfFinOrder v ∧ e (e v) = v := by
  obtain ⟨v,hv⟩ := IsCyclic.exists_generator (α := H)
  have ho : orderOf v = 0 := Infinite.orderOf_eq_zero_of_forall_mem_zpowers hv
  have hn : ¬ IsOfFinOrder v := fun h => h.orderOf_pos.ne' ho
  obtain ⟨a,ha⟩ := hv (e v)
  obtain ⟨b,hb⟩ := hv (e.symm v)
  change v^a = e v at ha
  change v^b = e.symm v at hb
  have hh : v^(a*b) = v^(1 : ℤ) := by
    rw [zpow_mul,ha,← map_zpow,hb,e.apply_symm_apply,zpow_one]
  have hab := (injective_zpow_iff_not_isOfFinOrder.mpr hn) hh
  refine ⟨v,hn,?_⟩
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hab with h | h
  · have he : e v = v := by simpa [h.1] using ha.symm
    rw [he,he]
  · have he : e v = v⁻¹ := by simpa [h.1] using ha.symm
    rw [he,map_inv,he,inv_inv]

theorem deletion_conj_mem {G : Subgroup V} {ι : Type*} {T : ι → Cantor}
    {i : ι} {c : V} (hc : c ∈ G) (hfix : ∀ j, c • T j = T j)
    {d : V} (hd : d ∈ deletion G T i) : c*d*c⁻¹ ∈ deletion G T i := by
  rw [mem_deletion] at hd ⊢
  refine ⟨G.mul_mem (G.mul_mem hc hd.1) (G.inv_mem hc),fun j hj => ?_⟩
  rw [identityLocus_conj,Set.mem_smul_set_iff_inv_smul_mem,inv_fixed (hfix j)]
  exact hd.2 j hj

/-- Restrict conjugation by a normalizer to a subgroup. -/
def normalizerAut {D : Subgroup V} (c : V)
    (h : ∀ d ∈ D, c*d*c⁻¹ ∈ D) (h' : ∀ d ∈ D, c⁻¹*d*c ∈ D) : D ≃* D where
  toFun d := ⟨c*d*c⁻¹,h d d.property⟩
  invFun d := ⟨c⁻¹*d*c,h' d d.property⟩
  left_inv d := by apply Subtype.ext; show c⁻¹*(c*(d : V)*c⁻¹)*c = d; group
  right_inv d := by apply Subtype.ext; show c*(c⁻¹*(d : V)*c)*c⁻¹ = d; group
  map_mul' d e := by
    apply Subtype.ext
    show c*((d : V)*(e : V))*c⁻¹ = (c*d*c⁻¹)*(c*e*c⁻¹)
    group

theorem deletion_conj_mem_inv {G : Subgroup V} {ι : Type*} {T : ι → Cantor}
    {i : ι} {c : V} (hc : c ∈ G) (hfix : ∀ j, c • T j = T j)
    {d : V} (hd : d ∈ deletion G T i) : c⁻¹*d*c ∈ deletion G T i := by
  simpa only [inv_inv] using deletion_conj_mem (G.inv_mem hc) (fun j => inv_fixed (hfix j)) hd

theorem deletion_not_virtuallyCyclic {G : Subgroup V} {ι : Type*} {T : ι → Cantor}
    {i j : ι} (hZ : NoZ2 G) (hD : Infinite (deletion G T i))
    {c : V} (hc : c ∈ G) (hfix : ∀ j, c • T j = T j)
    (hij : j ≠ i) (hdisp : displacement c (T j) ≠ 0) :
    ¬ Group.IsVirtuallyCyclic (deletion G T i) := by
  intro hv
  let D := deletion G T i
  let _ : Infinite D := hD
  obtain ⟨P,hP,_,hcyc,hInf⟩ := exists_characteristic_infinite_cyclic hv
  let e : D ≃* D := normalizerAut c
    (fun d hd => deletion_conj_mem hc hfix hd) (fun d hd => deletion_conj_mem_inv hc hfix hd)
  have heP : P.map e.toMonoidHom = P := Subgroup.characteristic_iff_map_eq.mp hP e
  let eP : P ≃* P := (e.subgroupMap P).trans (MulEquiv.subgroupCongr heP)
  let _ := hcyc
  let _ := hInf
  obtain ⟨v,hvo,hvv⟩ := infinite_cyclic_aut_square eP
  let w : V := ((v : D) : V)
  have hwD : w ∈ D := (v : D).property
  have hwG := deletion_le G T i hwD
  have hwI := (mem_deletion.mp hwD).2 j hij
  have hwfix := smul_eq_of_mem_identityLocus hwI
  have hwzero := displacement_eq_zero_of_mem_identityLocus hwI
  have hwInf : ¬ IsOfFinOrder w := by
    intro hh
    exact hvo (P.subtype_injective.isOfFinOrder_iff.mp
      (D.subtype_injective.isOfFinOrder_iff.mp hh))
  have heq : c*(c*w*c⁻¹)*c⁻¹ = w := by
    exact congrArg (fun z : P => ((z : D) : V)) hvv
  have hcomm : Commute w (c^2) := by
    show w*c^2 = c^2*w
    calc
      w*c^2 = (c*(c*w*c⁻¹)*c⁻¹)*c^2 := by rw [heq]
      _ = c^2*w := by rw [pow_two]; group
  let a : G := ⟨w,hwG⟩
  let b : G := ⟨c^2,G.pow_mem hc 2⟩
  have hab : Commute a b := Subtype.ext hcomm.eq
  apply hZ
  apply embedsZ2_of_commuting_relation hab
  intro m n hrel
  have hrel' : w^m * (c^2)^n = 1 := congrArg Subtype.val hrel
  have hd := congrArg (fun u : V => displacement u (T j)) hrel'
  rw [displacement_mul,zpow_smul_of_fixed (pow_smul_of_fixed (hfix j) 2),
    displacement_zpow_of_fixed hwfix,hwzero,displacement_zpow_of_fixed (pow_smul_of_fixed (hfix j) 2),
    displacement_pow_of_fixed (hfix j),displacement_one] at hd
  have hn : n = 0 := by
    have hh : n * (2 * displacement c (T j)) = 0 := by simpa using hd
    exact (mul_eq_zero.mp hh).resolve_right (mul_ne_zero (by norm_num) hdisp)
  subst n
  exact ⟨zpow_eq_one_of_infinite_iff hwInf |>.mp (by simpa using hrel'),rfl⟩

/-- The deletion orbit closure is invariant also under the normalizing
element, as both it and its inverse fix the original ray. -/
theorem deletion_orbitClosure_normalizer {G : Subgroup V} {ι : Type*} {T : ι → Cantor}
    (i : ι) {c : V} (hc : c ∈ G) (hfix : ∀ j, c • T j = T j) :
    MapsTo (c • ·) (closure (MulAction.orbit (deletion G T i) (T i)))
      (closure (MulAction.orbit (deletion G T i) (T i))) := by
  apply MapsTo.closure _ (continuous_action c)
  rintro _ ⟨d,rfl⟩
  let e : deletion G T i := ⟨c*d*c⁻¹,deletion_conj_mem hc hfix d.property⟩
  refine ⟨e,?_⟩
  change (c*(d : V)*c⁻¹) • T i = c • ((d : V) • T i)
  rw [mul_smul,mul_smul,inv_fixed (hfix i)]

theorem deletion_orbits_infinite {G : Subgroup V} {ι : Type*} [Finite ι] [DecidableEq ι]
    {T : ι → Cantor} {i j : ι} (hZ : NoZ2 G)
    (hK : Finite (jointKernel G T)) (hD : Infinite (deletion G T i))
    {c : V} (hc : c ∈ G) (hfix : ∀ j, c • T j = T j)
    (hij : j ≠ i) (hdisp : displacement c (T j) ≠ 0)
    {z : Cantor} (hz : z ∈ closure (MulAction.orbit (deletion G T i) (T i))) :
    (MulAction.orbit (deletion G T i) z).Infinite := by
  classical
  by_contra hn
  have hf : (MulAction.orbit (deletion G T i) z).Finite := Set.not_infinite.mp hn
  let _ := hf.to_subtype
  let _ : (MulAction.stabilizer (deletion G T i) z).FiniteIndex := by
    have : Finite (deletion G T i ⧸ MulAction.stabilizer (deletion G T i) z) :=
      Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer _ _)
    exact Subgroup.finiteIndex_of_finite_quotient
  exact deletion_not_virtuallyCyclic hZ hD hc hfix hij hdisp
    (virtuallyCyclic_of_finiteIndex _ (deletion_stabilizer_virtuallyCyclic hK i hz))

end Trichotomy
