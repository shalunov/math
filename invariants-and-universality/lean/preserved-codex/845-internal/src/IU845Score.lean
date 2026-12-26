import IU845Law

namespace IU845
universe u
variable {M : Type u} [L.Structure M]
variable {w C coin z o Y q U τ N r f : M}

theorem ZF.hitImage (Z : ZF M) (C Y q N r : M) :
    ∃ A, HitImage C Y q N r A := by
  apply Z.sep Y (Hits C q N r)
  change D (fun v : Fin 1 → M => Hits C q N r (v 0))
  unfold Hits
  by_formula

def PositiveHit (C Y q U N r : M) := ∃ A, HitImage C Y q N r A ∧ A ∈ₘ U

theorem ZF.hitUnique (Z : ZF M) {A B : M} (h : HitImage C Y q N r A)
    (k : HitImage C Y q N r B) : A = B :=
  Z.ext A B (fun y => (h y).trans (k y).symm)

theorem scoreBit (Z : ZF M) (ind : Indicator z o Y U τ) (C N q r v : M) :
    Score C Y q τ N r v ↔ Bit z o (PositiveHit C Y q U N r) v := by
  obtain ⟨A,hA⟩ := Z.hitImage C Y q N r
  have eq : PositiveHit C Y q U N r ↔ A ∈ₘ U :=
    ⟨fun ⟨_,hB,hU⟩ => Z.hitUnique hB hA ▸ hU, fun hu => ⟨A,hA,hu⟩⟩
  rw [eq]
  have sub : Sub A Y := fun y hy => ((hA y).mp hy).1
  rw [show Bit z o (A ∈ₘ U) v ↔ At τ A v from (ind.2 A sub v).symm]
  exact ⟨fun ⟨_,hB,h⟩ => Z.hitUnique hB hA ▸ h,fun h => ⟨A,hA,h⟩⟩

theorem scoreGraph (Z : ZF M) (ind : Indicator z o Y U τ) (C N q : M) :
    ∃ f, Graph f (fun t => t ∈ₘ C) (fun v => v = z ∨ v = o) ∧
      ∀ t, t ∈ₘ C → ∀ v, At f t v ↔ Score C Y q τ N t v := by
  have d : D (fun v : Fin 1 → M => PositiveHit C Y q U N (v 0)) := by
    unfold PositiveHit HitImage Hits
    by_formula
  obtain ⟨g,hg,h⟩ := Z.bitGraph C z o _ d
  exact ⟨g,hg,fun t ht v => (h t ht v).trans (scoreBit Z ind C N q t v).symm⟩

theorem scopeEmptyValue (Z : ZF M) (s : Scope w C coin z o Y q) :
    Borel w C z ∧ At coin z z := by
  have hz := s.2.2.2.1
  have hb : Borel w C z := by
    refine ⟨fun i hi => (hz i hi).elim, ?_⟩
    intro S hs _
    exact hs.2.2.1 C z hs.2.1 (fun i =>
      ⟨fun h => (hz i h).elim, fun h => (h.2 h.1).elim⟩)
  have law := s.2.2.2.2.2.1.1.1
  obtain ⟨v,hv⟩ := law.1.get hb
  exact ⟨hb,Z.emptyEq (law.2.1 z v hz hv) hz ▸ hv⟩

/-- For an internally coded indicator, the simple integral is the completed
measure of its one-level. That level admits an empty lower sandwich and
a Borel null upper sandwich exactly when the score vanishes almost surely. -/
theorem integral_zero_iff (Z : ZF M) (s : Scope w C coin z o Y q)
    (g : Graph f (fun t => t ∈ₘ C) (fun v => v = z ∨ v = o)) :
    Integral01 w C coin z o f z ↔ Null w C coin z (fun t => ¬ At f t z) := by
  constructor
  · rintro ⟨_,S,hS,_,B,D,_,hd,_,hsub,_,hv⟩
    refine ⟨D,hd,hv,?_⟩
    intro t ht nt
    obtain ⟨v,h⟩ := g.get ht
    rcases (g.pair h).2 with rfl|rfl
    · exact (nt h).elim
    · exact hsub t ((hS t).mpr ⟨ht,h⟩)
  · rintro ⟨D,hd,hv,hsub⟩
    obtain ⟨S,hS⟩ := Z.sep C (fun t => At f t o)
      (dAt (atomParam f) (atomVar (0 : Fin 1)) (atomParam o))
    obtain ⟨hb,hz⟩ := scopeEmptyValue Z s
    refine ⟨g,S,hS,fun t ht => ((hS t).mp ht).1,z,D,hb,hd,
      fun t ht => (s.2.2.2.1 t ht).elim,?_,hz,hv⟩
    intro t ht
    obtain ⟨tc,to'⟩ := (hS t).mp ht
    exact hsub t tc fun tz => s.distinct Z (g.uniq to' tz)

/-- This includes actual construction of each internal score graph and both
directions of the equivalence, even without assuming the receiver. -/
theorem zero_expected_iff_raw (Z : ZF M) (s : Scope w C coin z o Y q)
    (ind : Indicator z o Y U τ) :
    ExpectedZero w C coin z o Y q τ ↔ RawZero w C coin z Y q τ := by
  constructor
  · intro e N hn
    obtain ⟨g,hg,hi⟩ := e N hn
    obtain ⟨B,hb,hv,h⟩ := (integral_zero_iff Z s hi.1).mp hi
    exact ⟨B,hb,hv,fun t ht bad => h t ht fun a => bad ((hg t ht z).mp a)⟩
  · intro h N hn
    obtain ⟨g,gr,hg⟩ := scoreGraph Z ind C N q
    obtain ⟨B,hb,hv,sub⟩ := h N hn
    exact ⟨g,hg,(integral_zero_iff Z s gr).mpr
      ⟨B,hb,hv,fun t ht bad => sub t ht fun a => bad ((hg t ht z).mpr a)⟩⟩

end IU845
