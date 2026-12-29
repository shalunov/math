import RR.Chosen
import RR.Energy
open Set Filter MeasureTheory RR.Fetch RR.Laws RR.Cube RR.Fourier
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor)
open scoped Classical ENNReal
namespace RR.Decor
noncomputable section

def one (i : ℕ) : Finset ℕ := {i}
def coeff (f : Tape → ℝ) (i : ℕ) := ∫ w, f w * char (one i) w ∂fairHaar

theorem bessel (D : Finset ℕ) {f : Tape → ℝ} (h : Continuous f)
    (b : ∀ w, f w ^ 2 ≤ 1) : ∑ i ∈ D, coeff f i ^ 2 ≤ 1 := by
  let p := poly D one (coeff f)
  have t : Continuous p := poly_cont _ _ _
  have a : (∫ w, f w * p w ∂fairHaar) = ∑ i ∈ D, coeff f i ^ 2 := by
    have e (w : Tape) : f w * p w =
        ∑ i ∈ D, coeff f i * (f w * char (one i) w) := by
      simp only [p,poly,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    simp_rw [e]
    rw [integral_finsetSum (f:=fun i w => coeff f i * (f w * char (one i) w)) D (fun i _ => integr (continuous_const.mul (h.mul (cont (one i)))))]
    simp only [integral_const_mul,pow_two,coeff]
  have c : (∫ w, p w ^ 2 ∂fairHaar) = ∑ i ∈ D, coeff f i ^ 2 :=
    parseval D one _ (fun i _ j _ e => by simpa [one] using e)
  have m : (∫ w, 2 * (f w * p w) - p w ^ 2 ∂fairHaar) ≤ (1:ℝ) := by
    have u := integral_mono (μ:=fairHaar)
      (integr (show Continuous (fun w => 2 * (f w * p w) - p w ^ 2) from
        (continuous_const.mul (h.mul t)).sub (t.pow 2)))
      (integrable_const (1:ℝ)) (fun w => by
        change 2 * (f w * p w) - p w ^ 2 ≤ 1
        nlinarith [b w,sq_nonneg (f w - p w)])
    simpa using u
  rw [integral_sub (f:=fun w => 2 * (f w * p w)) (g:=fun w => p w ^ 2) ((integr (h.mul t)).const_mul _) (integr (t.pow 2)),integral_const_mul,a,c] at m
  linarith

def test (U : Set Tape) (v w : Tape) : ℝ := U.indicator (fun _ => (1:ℝ)) (join (v,w))
def proj (U : Set Tape) (v : Tape) := coeff (test U v)

theorem range_test (U : Set Tape) (v w : Tape) : 0 ≤ test U v w ∧ test U v w ≤ 1 := by
  unfold test
  by_cases l : join (v,w) ∈ U <;> simp [l]

theorem test_cont (d : ℕ) (v : Tape) : Continuous (test (patch d) v) :=
  ((clopen d).continuous_indicator continuous_const).comp
    (join_continuous.comp (continuous_const.prodMk continuous_id))

theorem sum_sq (d : ℕ) (v : Tape) (D : Finset ℕ) :
    ∑ i ∈ D, proj (patch d) v i ^ 2 ≤ 1 :=
  bessel D (test_cont d v) fun w => by
    obtain ⟨l,u⟩ := range_test (patch d) v w
    nlinarith

theorem far (d i : ℕ) (l : d.unpair.1 ≤ i) (v : Tape) : proj (patch d) v i = 0 := by
  have b (w : Tape) : test (patch d) v (flip i w) = test (patch d) v w := by
    have e : join (v,flip i w) ∈ patch d ↔ join (v,w) ∈ patch d := by
      simp only [patch,InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.tiles_mem
        (pattern_read _ _)]
      have g (j : ℕ) (u : j < d.unpair.1) : join (v,flip i w) j = join (v,w) j := by
        simp [InvariantsUniversality.Chapter8.MissingMass.join,Fourier.flip,rawXor,show j/2 ≠ i by omega]
      exact ⟨pattern_read _ _ _ _ g,pattern_read _ _ _ _ (fun j u => (g j u).symm)⟩
    simp [test,Set.indicator,e]
  have m : Measurable (flip i) :=
    (InvariantsUniversality.Chapter8.ClassHitTests.rawXor_translate_cont _).measurable
  have t : fairHaar.map (flip i) = fairHaar := InvariantsUniversality.JPCube.fairHaar_translate _
  have e := integral_map (μ:=fairHaar) m.aemeasurable
    ((test_cont d v).mul (cont (one i))).aestronglyMeasurable
  rw [t] at e
  simp only [Pi.mul_apply,b,flip_eq,show i ∈ one i by simp [one],ite_true,mul_neg,integral_neg] at e
  unfold proj coeff
  linarith

end
end RR.Decor
