module
public import SKConditional

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}

variable {r : ℕ}

def catchNegative (a : Fin r → ℝ) (x : Fin r × Fin r → ℝ) :=
  Real.sqrt (max (-(∑ i, ∑ j, a i * a j * x (i,j))) 0)

theorem catch_cont (a : Fin r → ℝ) : Continuous (catchNegative a) :=
  Continuous.sqrt (Continuous.max (Continuous.neg (continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _))) continuous_const)

theorem grid_hankel (hl : GridLimit hg hb μ) (t : Fin r → Tick β) (a : Fin r → ℝ)
    (ht : ∀ i, (t i).val ≤ β/2) :
    ∀ᵐ z ∂(μ : Measure _), 0 ≤ hankel (profile Γ hb z) (fun i => (t i).val) a := by
  choose u hu hv using fun q : Fin r × Fin r =>
    fold_time hb (t q.1) (t q.2) (ht _) (ht _)
  let f := gridForm t a u (catchNegative a) hb
  let H := fun z => hankel (profile Γ hb z) (fun i => (t i).val) a
  have e {z} (hz : GridGood Γ hb z) : f z = max (-H z) 0 * H z := by
    have g (i j : Fin r) : profile Γ hb z (u (i,j)).val =
        profile Γ hb z ((t i).val+(t j).val) := hv (i,j) hg hz
    rw [show f z = _ from conditioned_value t a u (catchNegative a) hg hz ht,catchNegative,
      Real.sq_sqrt (le_max_right _ _)]
    simp only [g,H,hankel]
  have hn : 0 ≤ᵐ[(μ : Measure _)] fun z => -f z := by
    filter_upwards [grid_good hl] with z hz
    change 0 ≤ -f z
    rw [e hz]
    rcases le_total 0 (H z) with h|h
    · rw [max_eq_right (neg_nonpos.mpr h),zero_mul,neg_zero]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) h)
  have hi := ((grid_form_cont t a u (catchNegative a) hb (catch_cont a)).integrable_of_hasCompactSupport
    (μ := (μ : Measure _)) (HasCompactSupport.of_compactSpace _)).neg
  have h : (∫ z, -f z ∂(μ : Measure _)) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    rw [integral_neg]
    exact neg_nonpos.mpr (grid_positive t a u (catchNegative a) hl (catch_cont a) ht hu)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp h
  filter_upwards [hz,grid_good hl] with z he hgood
  change -f z = 0 at he
  change 0 ≤ H z
  by_contra! c
  rw [e hgood] at he
  exact (mul_neg_of_pos_of_neg (lt_max_of_lt_left (neg_pos.mpr c)) c).ne (neg_eq_zero.mp he)

def HankelPositive (β : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ (r : ℕ) (t a : Fin r → ℝ), (∀ i, t i ∈ Icc 0 (β/2)) → 0 ≤ hankel c t a

-- REPORTS
end SK
end
end
#check SK.catch_cont
#print axioms SK.catch_cont
#check SK.grid_hankel
#print axioms SK.grid_hankel
