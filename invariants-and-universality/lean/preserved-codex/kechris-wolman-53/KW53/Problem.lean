import KW53.Rows

/-! Kechris–Wolman Problem 5.3, both fields for E₁ in ordinary ZFC. -/
open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.JPCube
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

namespace InvariantsUniversality.KechrisWolman

theorem no_choice_P {B : Set Cantor} (hb : MeasurableSet B) (hr : B ∈ residual Cantor) :
    ¬ HasChoice (P B) := by
  rintro ⟨f,hf,inside,hi⟩
  let := residual_neBot
  obtain ⟨z,hz⟩ := (list_residual_hits hb hr hf hi).exists
  obtain ⟨m,h⟩ := inside (rows z) 0
  exact h m le_rfl ((Q_iff _ _ _).mpr (hz m 0))

theorem no_choice_compl {B : Set Cantor} (hb : MeasurableSet B) (hn : fairHaar B = 0) :
    ¬ HasChoice (P B)ᶜ := by
  rintro ⟨f,hf,inside,hi⟩
  obtain ⟨z,hz⟩ := (list_ae_avoids hb hn hf hi).exists
  apply inside (rows z) 0
  exact ⟨0, fun n _ q => hz n 0 ((Q_iff B (rows z n) (f (rows z) 0)).mp q)⟩

/-- Both answers are negative for every dense null Gδ in the question. -/
theorem problem_5_3 (B : Set Cantor) (hd : Dense B) (hg : IsGδ B) (hn : fairHaar B = 0) :
    ¬ HasChoice (P B) ∧ ¬ HasChoice (P B)ᶜ :=
  ⟨no_choice_P hg.measurableSet (residual_of_dense_Gδ hg hd),
   no_choice_compl hg.measurableSet hn⟩

/-- The same two fields are Borel, invariant and have the claimed large sections. -/
theorem problem_5_3_full (B : Set Cantor) (hd : Dense B) (hg : IsGδ B)
    (hn : fairHaar B = 0) :
    MeasurableSet (P B) ∧ MeasurableSet (P B)ᶜ ∧
    InvariantField (P B) ∧ InvariantField (P B)ᶜ ∧
    (∀ x : Rows, fairHaar {y | (x,y) ∈ P B} = 1) ∧
    (∀ x : Rows, {y | (x,y) ∈ (P B)ᶜ} ∈ residual Cantor) ∧
    ¬ HasChoice (P B) ∧ ¬ HasChoice (P B)ᶜ := by
  have m := P_borel hg.measurableSet
  refine ⟨m, m.compl, P_invariant B, ?_, ?_,
    P_compl_residual (residual_of_dense_Gδ hg hd), problem_5_3 B hd hg hn⟩
  · exact fun x x' h y => not_congr (P_invariant B x x' h y)
  · intro x
    have ms : MeasurableSet {y | (x,y) ∈ P B} := m.preimage measurable_prodMk_left
    exact (mem_ae_iff_prob_eq_one ms).mp (P_conull hn x)

/-- Explicit witnesses to failure of the two large-section choice properties for E₁. -/
theorem E1_large_section_counterexamples :
    ∃ S : Set (Rows × Cantor), MeasurableSet S ∧ MeasurableSet Sᶜ ∧
      InvariantField S ∧ InvariantField Sᶜ ∧
      (∀ x : Rows, fairHaar {y | (x,y) ∈ S} = 1) ∧
      (∀ x : Rows, {y | (x,y) ∈ Sᶜ} ∈ residual Cantor) ∧
      ¬ HasChoice S ∧ ¬ HasChoice Sᶜ := by
  obtain ⟨B,hd,hg,hn⟩ := dense_null_Gδ_exists
  exact ⟨P B, problem_5_3_full B hd hg hn⟩

end InvariantsUniversality.KechrisWolman

