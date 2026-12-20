module
public import SKTestCenter

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {T : (Fin m → History n) → ℝ}

def testAvg (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (T : (Fin m → History n) → ℝ) :=
  ∫ z, sampleTest Γ β γ X a T z ∂combinedLaw n

def centeredPairing (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ)
    (p : ℕ) (e : Fin m) (T : (Fin m → History n) → ℝ) :=
  annealedPairing Γ β γ X a p e T -
  annealedPairing (n:=n) Γ β γ X a p (0:Fin 1) (fun _ => 1) * testAvg Γ β γ X a T

theorem centered_error (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern)
    (k : ℕ) (e : Fin m) (w : Tame T) (u : ∀ x, |T x| ≤ 1) :
    |centeredPairing Γ β γ X a (k+1) e T| ≤ normalizedSpread n Γ β γ X a k := by
  let c := ∫ z : Combined n, ∫ p, actualSource β k z p ∂livePaths Γ β γ X a z ∂combinedLaw n
  let B := powerScale n k γ * a k
  have g : 0 < powerScale n k γ := by unfold powerScale;positivity
  have y : powerScale n k γ ≤ B := le_mul_of_one_le_right g.le (ha k).1
  have h : c = B * annealedPairing (n:=n) Γ β γ X a (k+1) (0:Fin 1) (fun _ => 1) := by
    refine Eq.trans ?_ (sample_parts hg hb hn ha γ X k (0:Fin 1) (tame_const 1)).2.2
    apply integral_congr_ae
    filter_upwards [live_ae hg hb hn γ ha X] with z r
    have := r.1
    exact (one_score (μ:=livePaths Γ β γ X a z) β k z.2).symm
  have i := sample_parts hg hb hn ha γ X k e w
  have j := (sample_test_int hg hb hn ha γ X w).const_mul c
  have l := (abs_integral_le_integral_abs (μ:=combinedLaw n)
    (f:=fun z => sampleScore Γ β γ X a k e T z - c * sampleTest Γ β γ X a T z)).trans
    (integral_mono_ae (i.1.sub j).abs (score_abs_int hg hb hn ha γ X k c) (by
      filter_upwards [live_ae hg hb hn γ ha X] with z r
      have := r.1
      exact test_center (μ:=livePaths Γ β γ X a z) e w u (source_tame β (z.2 k)) c))
  rw [integral_sub i.1 j,i.2.2,integral_const_mul] at l
  rw [normalizedSpread,le_div_iff₀ g,mul_comm]
  refine (mul_le_mul_of_nonneg_right y (abs_nonneg _)).trans ?_
  rw [← abs_of_pos (g.trans_le y),← abs_mul,centeredPairing,mul_sub,← mul_assoc B,← h]
  exact l

-- REPORTS
end SK
end
end
#check SK.centered_error
#print axioms SK.centered_error
