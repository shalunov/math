import PrintedLocalSelectionFull821

/-!
# Selection on positive Borel domains

The compatible-play graph is closed even when the payoff relation is arbitrary.
The import above supplies the analytic selection and pasting theorems through
`PrintedRawComparisons842Aggregate` and its import `SharpRepairFrontierMaps`.
-/

open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators

namespace InvariantsUniversality.Chapter8.LocalSelection
noncomputable section

/-- Each pair of bits only uses the first `n` ban codes. -/
theorem continuous_measureSelectionBits (s : SelectionMeasureI) (n : ℕ) :
    Continuous (fun u : ℕ → ℕ => measureSelectionBits s (enumBanCode ∘ u) n) := by
  have prefixCont : Continuous (fun u : ℕ → ℕ => fun i : Fin n => u i) :=
    continuous_pi fun i => continuous_apply (i : ℕ)
  have readCont : Continuous (fun v : Fin n → ℕ => s n (enumBanCode ∘ v)) :=
    continuous_of_discreteTopology
  exact readCont.comp prefixCont

/-- Legality is closed coordinate by coordinate. The tape read from a play
is continuous even for an arbitrary strategy. -/
theorem isClosed_branchReadingProp (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) :
    IsClosed {p : Tape × (ℕ → ℕ) | branchReadingProp s ε p.1 p.2} := by
  have legal : IsClosed {u : ℕ → ℕ | measureLegalBans ε (enumBanCode ∘ u)} := by
    rw [show {u : ℕ → ℕ | measureLegalBans ε (enumBanCode ∘ u)} =
        ⋂ n, {u : ℕ → ℕ | fairHaar (enumBanCode (u n)).carrier ≤ ε n} by
      ext u
      simp only [mem_ofPred_eq, mem_iInter, measureLegalBans, comp_apply]]
    exact isClosed_iInter fun n =>
      (isClosed_discrete {k : ℕ | fairHaar (enumBanCode k).carrier ≤ ε n}).preimage
        (continuous_apply n : Continuous (fun u : ℕ → ℕ => u n))
  have reads : Continuous (fun u : ℕ → ℕ => fun n =>
      (measureSelectionBits s (enumBanCode ∘ u) n).1) :=
    continuous_pi fun n => (continuous_measureSelectionBits s n).fst
  exact (legal.preimage (continuous_snd (X := Tape))).inter
    (isClosed_eq continuous_fst (reads.comp continuous_snd))

theorem measurableSet_branchReadingProp (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) :
    MeasurableSet {p : Tape × (ℕ → ℕ) | branchReadingProp s ε p.1 p.2} :=
  (isClosed_branchReadingProp s ε).measurableSet

theorem analyticSet_branchReadingProp (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) :
    AnalyticSet {p : Tape × (ℕ → ℕ) | branchReadingProp s ε p.1 p.2} := by
  let : PolishSpace (Tape × (ℕ → ℕ)) := PolishSpace.mk
  exact (measurableSet_branchReadingProp s ε).analyticSet

theorem analyticSet_measureSelectionProjection (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) :
    AnalyticSet (measureSelectionProjection s ε) := by
  have e : measureSelectionProjection s ε =
      Prod.fst '' {p : Tape × (ℕ → ℕ) | branchReadingProp s ε p.1 p.2} := by
    ext r
    constructor
    · intro hr
      obtain ⟨u, hu⟩ := branchReadingProp_live s ε hr
      exact ⟨(r, u), hu, rfl⟩
    · rintro ⟨⟨x, u⟩, h, rfl⟩
      exact ⟨enumBanCode ∘ u, h⟩
  rw [e]
  exact (analyticSet_branchReadingProp s ε).image_of_continuous continuous_fst

/-- Determinacy only on Borel domains whose mass exceeds the worst-case
cost of the positive ban budget. -/
def BorelMeasureGames821 (R : Tape → Tape → Prop) : Prop :=
  ∀ (A : Set Tape) (ε : ℕ → ℝ≥0∞),
    MeasurableSet A →
    (∀ n, 0 < ε n) →
    (∑' n, (4 : ℝ≥0∞)^(n+1) * ε n) < fairHaar A →
    MeasureSelectionGameDetermined R A ε

/-- For any fixed strategy the selected plays are compatible everywhere
on a Borel subset of the projection with the same Haar mass. -/
theorem branchReadingProp_borel_selection (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) :
    ∃ (B : Set Tape) (u : Tape → ℕ → ℕ), MeasurableSet B ∧ Measurable u ∧
      B =ᵐ[fairHaar] measureSelectionProjection s ε ∧
      ∀ r ∈ B, branchReadingProp s ε r (u r) := by
  obtain ⟨C, D, mC, _, hCP, hPD, hDC⟩ :=
    InvariantsUniversality.Transport.SharpRepair.analytic_borel_core fairHaar
      (analyticSet_measureSelectionProjection s ε)
  obtain ⟨u, mu, hu⟩ :=
    InvariantsUniversality.Transport.Transfer.analytic_finite_law_borel_selection
      fairHaar (analyticSet_branchReadingProp s ε)
  let E := {r : Tape | branchReadingProp s ε r (u r)}
  have mE : MeasurableSet E :=
    (measurable_id.prodMk mu) (measurableSet_branchReadingProp s ε)
  refine ⟨C ∩ E, u, mC.inter mE, mu, ?_, fun _ hr => hr.2⟩
  filter_upwards [ae_le_set.mpr hDC, hu] with r hDCr hur
  exact propext ⟨fun hr => hCP hr.1, fun hr =>
    ⟨hDCr (hPD hr), hur (branchReadingProp_live s ε hr)⟩⟩

/-- Read the witness from the second bits of the selected play.
Only the play relation is used for Borel selection. -/
theorem measureSelectionWinningI_borel_part {R : Tape → Tape → Prop} {A : Set Tape}
    (s : SelectionMeasureI) (ε : ℕ → ℝ≥0∞) (pos : ∀ n, 0 < ε n)
    (win : MeasureSelectionWinningI R A ε s) :
    ∃ (B : Set Tape) (g : Tape → Tape), MeasurableSet B ∧ Measurable g ∧
      B ⊆ A ∧ fairHaar B ≠ 0 ∧ ∀ r ∈ B, R r (g r) := by
  obtain ⟨B, u, mB, mu, hBP, reads⟩ := branchReadingProp_borel_selection s ε
  let out : (ℕ → ℕ) → Tape := fun v n => (measureSelectionBits s (enumBanCode ∘ v) n).2
  have mout : Measurable out :=
    measurable_pi_iff.mpr fun n => (continuous_measureSelectionBits s n).snd.measurable
  have good (r : Tape) (v : ℕ → ℕ) (hv : branchReadingProp s ε r v) :
      r ∈ A ∧ R r (out v) := by
    have w := win (enumBanCode ∘ v) hv.1
    rw [hv.2]
    exact ⟨w.1, w.2.1⟩
  refine ⟨B, out ∘ u, mB, mout.comp mu, fun r hr => (good r (u r) (reads r hr)).1,
    ?_, fun r hr => (good r (u r) (reads r hr)).2⟩
  exact (measure_congr hBP).trans_ne (measure_selection_positive_projection A ε pos s win)

theorem local_selection_positive_borel_games821 (R : Tape → Tape → Prop)
    (total : ∀ r, ∃ t, R r t) (det : BorelMeasureGames821 R)
    (A : Set Tape) (hA : MeasurableSet A) (mass : fairHaar A ≠ 0) :
    ∃ (B : Set Tape) (g : Tape → Tape), MeasurableSet B ∧ Measurable g ∧
      B ⊆ A ∧ fairHaar B ≠ 0 ∧ ∀ r ∈ B, R r (g r) := by
  obtain ⟨ε, pos, bound⟩ := choose_measure_selection_budget mass
  rcases det A ε hA pos bound with ⟨s, win⟩ | ⟨s, win⟩
  · exact measureSelectionWinningI_borel_part s ε pos win
  · exact ((no_measure_selection_II total A ε bound s) win).elim

/-- An essential supremum of the Borel selector domains is represented by
a countable union. Its Borel complement is the only domain on which we
need to ask for a further positive selector. -/
theorem local_selection_measure_borel_games821
    (R : Tape → Tape → Prop) (total : ∀ r, ∃ t, R r t)
    (det : BorelMeasureGames821 R) :
    ∃ f : Tape → Tape, Measurable f ∧ ∀ᵐ r ∂fairHaar, R r (f r) := by
  let C := {S : Set Tape | MeasurableSet S ∧
    ∃ f : Tape → Tape, Measurable f ∧ ∀ r ∈ S, R r (f r)}
  obtain ⟨D, sub, count, covers⟩ :=
    Measure.exists_ae_subset_biUnion_countable fairHaar (C := C) (fun _ h => h.1)
  have mU : MeasurableSet (⋃₀ D) := MeasurableSet.sUnion count fun _ h => (sub h).1
  have full : ∀ᵐ r ∂fairHaar, r ∈ ⋃₀ D := by
    apply ae_iff.mpr
    by_contra mass
    obtain ⟨B, f, mB, mf, inside, pos, ok⟩ :=
      local_selection_positive_borel_games821 R total det (⋃₀ D)ᶜ mU.compl mass
    have diff : B ⊆ B \ ⋃₀ D := fun _ hr => ⟨hr, inside hr⟩
    exact pos (measure_mono_null diff (ae_le_set.mp (covers B ⟨mB, f, mf, ok⟩)))
  obtain ⟨T, rfl⟩ := count.exists_eq_range (Set.Nonempty.of_sUnion full.exists)
  have mT (n : ℕ) : MeasurableSet (T n) := (sub (mem_range_self n)).1
  choose f mf valid using fun n => (sub (mem_range_self n)).2
  obtain ⟨g, mg, agrees, _⟩ :=
    InvariantsUniversality.Transport.Frontier.measurable_disjoint_piecewise_with_default
      (disjointed T) (MeasurableSet.disjointed mT) (disjoint_disjointed T) f mf (fun _ => false)
  refine ⟨g, mg, full.mono fun r hr => ?_⟩
  rw [sUnion_range, ← iUnion_disjointed] at hr
  obtain ⟨n, hn⟩ := mem_iUnion.mp hr
  rw [agrees n r hn]
  exact valid n r (disjointed_subset T n hn)

/-- Conditional local selection for an arbitrary total relation. The
measure games are confined to Borel domains with the stated budget. -/
theorem local_selection_borel_games821
    (R : Tape → Tape → Prop)
    (total : ∀ r, ∃ t, R r t)
    (det : BorelMeasureGames821 R)
    (cat : CategorySelectionGameDetermined R) :
    (∃ f : Tape → Tape, Measurable f ∧
      ∀ᵐ r ∂fairHaar, R r (f r)) ∧
    (∃ g : Tape → Tape, Measurable g ∧
      ∀ᶠ r in residual Tape, R r (g r)) :=
  ⟨local_selection_measure_borel_games821 R total det, local_selection_category R total cat⟩

end
end InvariantsUniversality.Chapter8.LocalSelection
