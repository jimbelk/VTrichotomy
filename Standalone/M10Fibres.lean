import M10Saturation

namespace Trichotomy.Algorithm.Grammar
variable {N T J : Type} [DecidableEq N] (g : Grammar N T) (eqv : List T → List T → Bool)

/-- Label a symbol by a representative word. Repeated representatives are harmless. -/
def decorateWith (E : N → List (List T)) : Grammar (N × List T) T where
  leaves := g.leaves.flatMap fun (a,w) =>
    ((E a).filter (eqv w)).map fun v => ((a,v),w)
  copies := g.copies.flatMap fun (a,b) =>
    (E b).flatMap fun w =>
      ((E a).filter (eqv w)).map fun v => ((a,v),(b,w))
  forks := g.forks.flatMap fun (a,b,c) =>
    (E b).flatMap fun u => (E c).flatMap fun v =>
      ((E a).filter (eqv (u ++ v))).map fun w => ((a,w),(b,u),(c,v))

variable [DecidableEq T]

def decorate (n : ℕ) : Grammar (N × List T) T :=
  let z := g.stageData n
  g.decorateWith eqv (readMemo z.1 z.2)

theorem dleaf {a : N} {u w : List T} {n : ℕ} :
    ((a,u),w) ∈ (g.decorate eqv n).leaves ↔
      (a,w) ∈ g.leaves ∧ u ∈ g.stage n a ∧ eqv w u = true := by
  simp [decorate,decorateWith,stage,List.mem_flatMap]

theorem dcopy {a b : N} {u v : List T} {n : ℕ} :
    ((a,u),(b,v)) ∈ (g.decorate eqv n).copies ↔
      (a,b) ∈ g.copies ∧ v ∈ g.stage n b ∧ u ∈ g.stage n a ∧ eqv v u = true := by
  simp [decorate,decorateWith,stage,List.mem_flatMap]

theorem dfork {a b c : N} {u v w : List T} {n : ℕ} :
    ((a,w),(b,u),(c,v)) ∈ (g.decorate eqv n).forks ↔
      (a,b,c) ∈ g.forks ∧ u ∈ g.stage n b ∧ v ∈ g.stage n c ∧
        w ∈ g.stage n a ∧ eqv (u ++ v) w = true := by
  simp [decorate,decorateWith,stage,List.mem_flatMap]

variable [Group J] (ev : List T → J) (mul : ∀ u v, ev (u ++ v) = ev u * ev v)
  (eqspec : ∀ u v, eqv u v = true ↔ ev u = ev v)
include mul eqspec

theorem decorate_sound {n : ℕ} {a : N × List T} {w : List T}
    (hd : (g.decorate eqv n).Derives a w) : g.Derives a.1 w ∧ ev w = ev a.2 := by
  induction hd with
  | leaf hr =>
    obtain ⟨hr,_,he⟩ := (g.dleaf eqv).mp hr
    exact ⟨.leaf hr,(eqspec _ _).mp he⟩
  | copy hr _ ih =>
    obtain ⟨hr,_,_,he⟩ := (g.dcopy eqv).mp hr
    exact ⟨.copy hr ih.1,ih.2.trans ((eqspec _ _).mp he)⟩
  | fork hr _ _ ih ik =>
    obtain ⟨hr,_,_,_,he⟩ := (g.dfork eqv).mp hr
    refine ⟨.fork hr ih.1 ik.1,?_⟩
    rw [mul,ih.2,ik.2,← mul]
    exact (eqspec _ _).mp he

theorem decorate_complete {n : ℕ} {s : N} {R : List N} (hc : g.ClosedAt eqv s n R)
    {a : N} {w v : List T} (hw : g.Derives a w) (ha : a ∈ R)
    (hv : v ∈ g.stage n a) (he : ev w = ev v) :
    (g.decorate eqv n).Derives (a,v) w := by
  induction hw generalizing v with
  | leaf hr => exact .leaf ((g.dleaf eqv).mpr ⟨hr,hv,(eqspec _ _).mpr he⟩)
  | copy hr hd ih =>
    have hb := hc.2.1 _ hr ha
    obtain ⟨u,hu,heu⟩ := g.covers eqv ev mul eqspec hc hd hb
    exact .copy ((g.dcopy eqv).mpr ⟨hr,hu,hv,(eqspec _ _).mpr (heu.symm.trans he)⟩)
      (ih hb hu heu)
  | fork hr hd hd' ih ik =>
    rcases hc.2.2.1 _ hr ha with ⟨hb,hc'⟩ | ⟨hb,hb'⟩ | ⟨hb,hb'⟩
    · obtain ⟨u,hu,heu⟩ := g.covers eqv ev mul eqspec hc hd hb
      obtain ⟨r,hr',her⟩ := g.covers eqv ev mul eqspec hc hd' hc'
      rw [mul,heu,her,← mul] at he
      exact .fork ((g.dfork eqv).mpr ⟨hr,hu,hr',hv,(eqspec _ _).mpr he⟩)
        (ih hb hu heu) (ik hc' hr' her)
    · obtain ⟨_,hu,_⟩ := g.covers eqv ev mul eqspec hc hd hb
      exact False.elim (hb' _ hu)
    · obtain ⟨_,hu,_⟩ := g.covers eqv ev mul eqspec hc hd' hb
      exact False.elim (hb' _ hu)

theorem fibre_iff {n : ℕ} {s : N} (h : g.saturated eqv s n = true)
    {v : List T} (hv : v ∈ g.stage n s) (w : List T) :
    (g.decorate eqv n).Derives (s,v) w ↔ g.Derives s w ∧ ev w = ev v := by
  obtain ⟨R,_,hc⟩ := (g.saturated_iff eqv).mp h
  exact ⟨fun hd => g.decorate_sound eqv ev mul eqspec hd,fun hw =>
    g.decorate_complete eqv ev mul eqspec hc hw.1 hc.1 hv hw.2⟩

end Trichotomy.Algorithm.Grammar
