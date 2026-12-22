module

public import OrdinalStages

@[expose] public section

open Set Order Function MeasureTheory
open scoped Ordinal

namespace InvariantsUniversality.HKLOrdinal

open HKLColoring HKLTerminal HKLSuccessor

section Recursion

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {E : Setoid X} {G : Set (X × X)} {D : Diagram X}
  (P : Context D E G) {enum : ℕ → ApproxIndex} (he : Surjective enum)

theorem advance_ne_start (b : Stage) : advance b ≠ start := by
  intro h
  have hh : b < start := h ▸ lt_advance b
  change b.val < (0 : Ordinal) at hh
  exact (not_lt_of_ge zero_le) hh

/-- The well-founded evaluator. The fallback clauses are not mathematical
hypotheses: the induction below proves that neither fallback is used. -/
noncomputable def stageStep (a : Stage) (older : ∀ b < a, OState E G) :
    OState E G := by
  classical
  exact if hn : a = start then initial E G
    else if hp : ∃ b, advance b = a then
      let b := Classical.choose hp
      have hb : b < a := Classical.choose_spec hp ▸ lt_advance b
      if hs : Supported b (older b hb) then
        Classical.choose (supported_transition_exists P he b hs)
      else initial E G
    else
      let below (b : Iio a) := older b.val b.property
      if hc : Chain below then Classical.choose (limit_exists hn below hc)
      else initial E G

noncomputable def ordinalRun (a : Stage) : OState E G :=
  (wellFounded_lt (α := Stage)).fix (stageStep P he) a

theorem ordinalRun_eq (a : Stage) :
    ordinalRun P he a = stageStep P he a (fun b _ => ordinalRun P he b) :=
  WellFounded.fix_eq _ _ _

theorem ordinalRun_zero : ordinalRun P he start = initial E G := by
  rw [ordinalRun_eq]
  unfold stageStep
  exact dite_eq_left rfl

theorem ordinalRun_succ {b : Stage} (h : Supported b (ordinalRun P he b)) :
    Nonempty (Transition D (ordinalRun P he b) (ordinalRun P he (advance b))
      enum id (freshAt b)) := by
  classical
  rw [ordinalRun_eq P he (advance b)]
  unfold stageStep
  rw [dite_eq_right (advance_ne_start b)]
  have hs : ∃ c, advance c = advance b := ⟨b,rfl⟩
  rw [dite_eq_left hs]
  have hbc : Classical.choose hs = b := advance_injective (Classical.choose_spec hs)
  simp only [hbc, dite_eq_left h]
  exact Classical.choose_spec (supported_transition_exists P he b h)

theorem ordinalRun_limit {a : Stage} (hn : a ≠ start) (hp : ¬ ∃ b, advance b = a)
    (hc : Chain (fun b : Iio a => ordinalRun P he b.val)) :
    LimitGeometry (fun b : Iio a => ordinalRun P he b.val) (ordinalRun P he a) := by
  classical
  have hExact : ordinalRun P he a = Classical.choose (limit_exists hn _ hc) := by
    rw [ordinalRun_eq P he a]
    unfold stageStep
    rw [dite_eq_right hn,dite_eq_right hp,dite_eq_left hc]
  exact hExact.symm ▸ Classical.choose_spec (limit_exists hn _ hc)

/-- Rank-support and compatibility against all earlier stages are proved
together, so a successor sees a genuinely unused color block and a limit
sees a genuinely coherent chain. -/
theorem ordinalRun_valid (a : Stage) :
    Supported a (ordinalRun P he a) ∧
      ∀ b < a, Extends (ordinalRun P he b) (ordinalRun P he a) := by
  classical
  induction a using (wellFounded_lt (α := Stage)).induction with
  | h a ih =>
    by_cases hz : a = start
    · subst a
      refine ⟨?_,?_⟩
      · rw [ordinalRun_zero]
        exact initial_supported E G
      · intro b hb
        exact (not_lt_of_ge (show start.val ≤ b.val from zero_le) hb).elim
    by_cases hs : ∃ b, advance b = a
    · obtain ⟨b,rfl⟩ := hs
      have hb := ih b (lt_advance b)
      obtain ⟨step⟩ := ordinalRun_succ P he hb.1
      obtain ⟨hext,hsup⟩ := supported_successor b hb.1 step
      refine ⟨hsup,fun c hca => ?_⟩
      rcases (le_of_lt_advance hca).lt_or_eq with hcb | rfl
      · exact (hb.2 c hcb).trans hext
      · exact hext
    · let below (b : Iio a) := ordinalRun P he b.val
      have hExt (b c : Iio a) (hbc : b ≤ c) : Extends (below b) (below c) := by
        rcases hbc.lt_or_eq with hlt | rfl
        · exact (ih c.val c.property).2 b.val hlt
        · exact Extends.refl _
      have hChain : Chain below := ⟨fun _ _ hh => (hExt _ _ hh).coarseLe,
        fun _ _ hh => (hExt _ _ hh).liveLe,fun hh => (hExt _ _ hh).sameColor⟩
      have hLim := ordinalRun_limit P he hz hs hChain
      exact ⟨limit_supports hLim (fun b => (ih b.val b.property).1),
        fun b hb => hLim.2.2 ⟨b,hb⟩⟩

/-- Every comparison of actual stages is coherent. -/
theorem ordinalRun_extends {a b : Stage} (h : a ≤ b) :
    Extends (ordinalRun P he a) (ordinalRun P he b) := by
  rcases h.lt_or_eq with hh | rfl
  · exact (ordinalRun_valid P he b).2 a hh
  · exact Extends.refl _

end Recursion

end InvariantsUniversality.HKLOrdinal
end
