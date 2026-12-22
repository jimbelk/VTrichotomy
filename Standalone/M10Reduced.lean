import M10Decision

/-! The effective reduced-word test in Lemma 9.2.
Evaluate the grammar also in the free group on the formal generators.
If the image is trivial, finite-image saturation detects this. A nontrivial
word in the image is witnessed by some finite derivation. -/
namespace Trichotomy.Algorithm
open Program
variable {n : ℕ}

def formalEq (u v : List (Letter n)) := decide (FreeGroup.reduce u = FreeGroup.reduce v)

theorem formal_spec (u v : List (Letter n)) :
    formalEq u v = true ↔ FreeGroup.mk u = FreeGroup.mk v := by
  rw [formalEq,decide_eq_true_iff]
  exact ⟨FreeGroup.reduce.exact,FreeGroup.reduce.sound⟩

theorem formal_mul (u v : List (Letter n)) :
    FreeGroup.mk (u ++ v) = FreeGroup.mk u * FreeGroup.mk v := FreeGroup.mul_mk.symm

def noRelation (L : Grammar Node (Letter n)) (b : Bound) :=
  closed L formalEq b && (L.stage b.1 startNode).all (fun w => formalEq w [])

def TrivialImage (L : Grammar Node (Letter n)) : Prop :=
  ∀ w, L.Derives startNode w → FreeGroup.mk w = 1

theorem noRelation_sound {L : Grammar Node (Letter n)} {b : Bound}
    (h : noRelation L b = true) : TrivialImage L := by
  rw [noRelation,Bool.and_eq_true,closed,decide_eq_true_iff,List.all_eq_true] at h
  intro w hw
  obtain ⟨v,hv,he⟩ := L.covers formalEq FreeGroup.mk formal_mul formal_spec h.1 hw h.1.1
  exact he.trans ((formal_spec _ _).mp (h.2 v hv))

theorem noRelation_complete {L : Grammar Node (Letter n)} (h : TrivialImage L) :
    ∃ b, noRelation L b = true := by
  have hf : (L.values FreeGroup.mk startNode).Finite := by
    apply (Set.finite_singleton 1).subset
    rintro _ ⟨w,hw,rfl⟩
    exact h w hw
  obtain ⟨b,hb⟩ := closed_exists L formalEq FreeGroup.mk formal_mul formal_spec hf
  refine ⟨b,?_⟩
  rw [noRelation,Bool.and_eq_true,List.all_eq_true]
  exact ⟨hb,fun w hw => (formal_spec w []).mpr (h w (L.stage_sound hw))⟩

def hasRelation (L : Grammar Node (Letter n)) (m : ℕ) :=
  (L.stage m startNode).any fun w => !(formalEq w [])

theorem hasRelation_iff (L : Grammar Node (Letter n)) :
    (∃ m, hasRelation L m = true) ↔ ¬ TrivialImage L := by
  simp only [hasRelation,List.any_eq_true,Bool.not_eq_true',TrivialImage]
  constructor
  · rintro ⟨m,w,hw,hh⟩ h
    have := (formal_spec w []).mpr (h w (L.stage_sound hw))
    simp [hh] at this
  · intro hn
    push Not at hn
    obtain ⟨w,hw,he⟩ := hn
    obtain ⟨m,hm⟩ := L.stage_complete hw
    exact ⟨m,w,hm,by cases hh : formalEq w [] with
      | false => rfl
      | true => exact (he ((formal_spec _ _).mp hh)).elim⟩

def relationTrial (L : Grammar Node (Letter n)) : Bound ⊕ ℕ → Bool
  | .inl b => noRelation L b
  | .inr m => hasRelation L m

theorem relationTerminates (L : Grammar Node (Letter n)) : ∃ t, relationTrial L t = true := by
  by_cases h : TrivialImage L
  · obtain ⟨b,hb⟩ := noRelation_complete h
    exact ⟨.inl b,hb⟩
  · obtain ⟨m,hm⟩ := (hasRelation_iff L).mpr h
    exact ⟨.inr m,hm⟩

def reducedTest (L : Grammar Node (Letter n)) :=
  (seek (relationTrial L) (relationTerminates L)).val.isRight

theorem reducedTest_iff (L : Grammar Node (Letter n)) :
    reducedTest L = true ↔ ¬ TrivialImage L := by
  generalize he : seek (relationTrial L) (relationTerminates L) = c
  unfold reducedTest
  rw [he]
  obtain ⟨b | m,h⟩ := c
  · exact ⟨fun h => (by cases h),fun hn => False.elim (hn (noRelation_sound (b := b) h))⟩
  · exact ⟨fun _ => (hasRelation_iff L).mp ⟨m,h⟩,fun _ => rfl⟩

theorem reduced_germ_test {t : Fin n → Table} {f : Fin n → V}
    (h : ∀ i, Represents (t i) (f i)) (c : RayCode) :
    reducedTest (program (alphabet n) (tables t) c).grammar = true ↔
      ∃ w : List (Letter n), w ≠ [] ∧ FreeGroup.IsReduced w ∧
        ray c ∈ identityLocus (eval (signed f) w) := by
  rw [reducedTest_iff,TrivialImage]
  push Not
  constructor
  · rintro ⟨w,hw,he⟩
    refine ⟨(FreeGroup.mk w).toWord,?_,FreeGroup.isReduced_toWord,?_⟩
    · intro hh
      exact he (FreeGroup.toWord_injective (hh.trans FreeGroup.toWord_one.symm))
    · rw [signed_eval,FreeGroup.mk_toWord,← signed_eval]
      exact (germ_grammar alphabet_all (signed_correct h) c w).mp hw
  · rintro ⟨w,hn,hr,hg⟩
    refine ⟨w,(germ_grammar alphabet_all (signed_correct h) c w).mpr hg,fun hh => hn ?_⟩
    rw [← hr.reduce_eq,← FreeGroup.toWord_mk,hh,FreeGroup.toWord_one]

end Trichotomy.Algorithm
