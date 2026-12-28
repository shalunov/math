import IUA41GridPull

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
namespace IUA41

variable {Z D : Type} [MeasurableSpace Z]

/-- A counting probability on the specified set of *labels*.  This
also makes sense for uncountable D. -/
structure ProbabilityOn (s : Set D) (q : D → ℝ) : Prop where
  nonneg : ∀ d, 0 ≤ q d
  outside : ∀ d, d ∉ s → q d = 0
  mass : ∑' d, ENNReal.ofReal (q d) = 1

def variation (p q : D → ℝ) := ∑' d, ENNReal.ofReal |p d - q d|

theorem variation_le {p q : D → ℝ} {s t : Set D} (hp : ProbabilityOn s p)
    (hq : ProbabilityOn t q) : variation p q ≤ 2 := by
  calc
    _ ≤ ∑' d, (ENNReal.ofReal (p d) + ENNReal.ofReal (q d)) := by
      apply ENNReal.tsum_le_tsum
      intro d
      rw [← ENNReal.ofReal_add (hp.nonneg d) (hq.nonneg d)]
      exact ENNReal.ofReal_le_ofReal (by
        simpa only [abs_of_nonneg (hp.nonneg d), abs_of_nonneg (hq.nonneg d)] using
          abs_sub (p d) (q d))
    _ = 2 := by rw [ENNReal.tsum_add, hp.mass, hq.mass, one_add_one_eq_two]

theorem sqrt_estimate {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ‖Real.sqrt p - Real.sqrt q‖ₑ ^ 2 ≤ ENNReal.ofReal |p - q| := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total p q with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [Real.sq_sqrt hp, Real.sq_sqrt hq,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg p)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [Real.sq_sqrt hp, Real.sq_sqrt hq,
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg q)]

theorem energy_norm {f : Z → ℝ} {μ : Measure Z} (hf : Measurable f) :
    eLpNorm f 2 μ = (∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_two]

namespace Grid

variable (G : Grid Z D)

/-- No measurability on D is needed. We test masses at active names
only, taking the usual zero extension to all pairs. -/
structure Weights where
  q : ℕ → Z → D → ℝ
  prob : ∀ n z, ProbabilityOn (range (G.label z)) (q n z)
  read : ∀ n, Measurable (G.active.indicator fun w => q n w.1 (G.name w.1 w.2))

namespace Weights

variable {G} (Q : G.Weights) (μ : Measure Z) [IsProbabilityMeasure μ]

def root (n : ℕ) (w : Z × ℕ) :=
  Real.sqrt ((G.active.indicator fun t => Q.q n t.1 (G.name t.1 t.2)) w)

theorem mroot (n : ℕ) : Measurable (Q.root n) := (Q.read n).sqrt

theorem root_slot (n : ℕ) (z : Z) (i : G.Slots z) :
    Q.root n (z,i.val) = Real.sqrt (Q.q n z (G.label z i)) := by
  exact congrArg Real.sqrt (indicator_of_mem (show (z,i.val) ∈ G.active from i.property) _)

theorem unit (n : ℕ) : (∫⁻ w, ‖Q.root n w‖ₑ ^ 2 ∂G.law μ) = 1 := by
  rw [G.integral _ ((Q.mroot n).enorm.pow_const (2 : ℕ))]
  have H (z : Z) : G.total (fun w => ‖Q.root n w‖ₑ ^ 2) z = 1 := by
    refine Eq.trans ?_ ((G.inject z).tsum_eq (f := fun d => ENNReal.ofReal (Q.q n z d))
      ?_ |>.trans (Q.prob n z).mass)
    · exact tsum_congr fun i => by
        change ‖Q.root n (z,i.val)‖ₑ ^ 2 = _
        rw [Q.root_slot n z i, Real.enorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs, Real.sq_sqrt ((Q.prob n z).nonneg _)]
    · intro d hd
      by_contra he
      exact hd (by simp [(Q.prob n z).outside d he])
  rw [funext H, lintegral_one, measure_univ]

theorem eunit (n : ℕ) : eLpNorm (Q.root n) 2 (G.law μ) = 1 := by
  rw [energy_norm (Q.mroot n), Q.unit, ENNReal.one_rpow]

theorem mem (n : ℕ) : MemLp (Q.root n) 2 (G.law μ) :=
  by rw [MemLp, Q.eunit]; norm_num

def vec (n : ℕ) : G.Hilb μ := (Q.mem μ n).toLp _

theorem vec_ae (n : ℕ) : ⇑(Q.vec μ n) =ᵐ[G.law μ] Q.root n :=
  (Q.mem μ n).coeFn_toLp

theorem norm_vec (n : ℕ) : ‖Q.vec μ n‖ = 1 := by
  rw [Lp.norm_def, eLpNorm_congr_ae (Q.vec_ae μ n), Q.eunit, ENNReal.toReal_one]

end Weights
end Grid
end IUA41
