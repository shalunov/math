import IUA41Comparison

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace IUA41


/-- A real-valued tsum equal to one cannot be the default value for a
nonsummable family. No countability structure on labels is needed. -/
theorem summable_of_unit {D : Type} {q : D → ℝ} (h : ∑' d, q d = 1) : Summable q := by
  by_contra hs
  exact zero_ne_one ((tsum_eq_zero_of_not_summable hs).symm.trans h)

/-- Identify the real sum of absolute differences with the nonnegative
extended-real expression used to apply Tonelli. -/
theorem real_variation {D : Type} {p q : D → ℝ}
    (hp : ∑' d, p d = 1) (hq : ∑' d, q d = 1) :
    variation p q = ENNReal.ofReal (∑' d, |p d - q d|) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun d => abs_nonneg (p d - q d))
    ((summable_of_unit hp).sub (summable_of_unit hq)).abs).symm

/-- Theorem A.4.1, with its hypotheses and conclusion written out.
Here 'actualDegree' is the book's quotient by mutual Turing reduction,
and 'ActualTuringLe' uses Nat.RecursiveIn with one tape oracle. -/
theorem theorem_A_4_1 (F G : Cantor → Cantor)
    (mf : Measurable F) (mg : Measurable G)
    (ef : ∀ x y, actualDegree x = actualDegree y → actualDegree (F x) = actualDegree (F y))
    (eg : ∀ x y, actualDegree x = actualDegree y → actualDegree (G x) = actualDegree (G y))
    (above : ∃ a : Cantor, ∀ x, ActualTuringLe a x →
      ActualTuringLe x (F x) ∧ ActualTuringLe x (G x))
    (fields : ∀ b : Cantor, ∃ c : Cantor, ActualTuringLe b c ∧
      ∃ p : ℕ → Cantor → Degree → ℝ,
        (∀ n x, ActualTuringLe c x →
          (∀ d, 0 ≤ p n x d) ∧ (∑' d, p n x d) = 1 ∧
            (∀ d, p n x d ≠ 0 → ∃ t, ActualTuringLe c t ∧
              actualDegree (F t) = actualDegree (F x) ∧ actualDegree (G t) = d)) ∧
        (∀ n, Measurable (fun w : {w : Cantor × Cantor //
          ActualTuringLe c w.1 ∧ ActualTuringLe c w.2 ∧
          actualDegree (F w.2) = actualDegree (F w.1)} =>
            p n w.val.1 (actualDegree (G w.val.2)))) ∧
        (∀ x x', ActualTuringLe c x → ActualTuringLe c x' →
          actualDegree (F x) = actualDegree (F x') →
          Tendsto (fun n => ∑' d, |p n x d - p n x' d|) atTop (𝓝 0))) :
    ∃ a : Cantor, ∀ x, ActualTuringLe a x → ActualTuringLe (F x) (G x) := by
  obtain ⟨a,ha⟩ := above
  apply approximate_fiber_comparison F G ⟨mf,ef⟩ ⟨mg,eg⟩
    ⟨a,fun x hx => (ha x hx).1⟩ ⟨a,fun x hx => (ha x hx).2⟩
  intro b
  obtain ⟨c,hc,p,hp,hm,ht⟩ := fields b
  refine ⟨c,hc,p,?_,hm,?_⟩
  · intro n x hx
    obtain ⟨hn,hs,hw⟩ := hp n x hx
    refine ⟨hn,?_,?_⟩
    · intro d hd
      by_contra ne
      obtain ⟨t,h₁,h₂,h₃⟩ := hw d ne
      exact hd ⟨t,⟨h₁,h₂⟩,h₃⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg hn (summable_of_unit hs),hs,ENNReal.ofReal_one]
  · intro x x' hx hx' sameF
    have L := ENNReal.tendsto_ofReal (ht x x' hx hx' sameF)
    rw [ENNReal.ofReal_zero] at L
    exact L.congr' (Eventually.of_forall fun n =>
      (real_variation (hp n x hx).2.1 (hp n x' hx').2.1).symm)

end IUA41
