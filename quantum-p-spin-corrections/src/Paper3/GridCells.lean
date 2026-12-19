module

public import Paper3.Admissible
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}
variable {k : ℕ}

def bin (β δ : ℝ) (n : ℕ) (y : Mesh k → ℝ) := {w : Paths n |
  total (Thermo.loss β k) w ≤ n*δ ∧ ∀ j, |q w (locate k j)-y j| ≤ δ}

theorem bin_meas (β δ : ℝ) (n : ℕ) (y : Mesh k → ℝ) : MeasurableSet (bin β δ n y) := by
  have hl := (total_B (site_B β (err_joint k)) n).meas
  apply (measurableSet_le hl measurable_const).inter
  change MeasurableSet {w : Paths n | ∀ j, |q w (locate k j)-y j| ≤ δ}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le
    ((((total_B (pair_site (locate k j)) n).meas.div_const n).sub_const (y j)).norm)
    measurable_const

theorem bin_net (k : ℕ) (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Mesh k → ℝ),
      ∀ (β : ℝ) (n : ℕ) (w : Paths n), total (Thermo.loss β k) w ≤ n*δ →
        ∃ i, w ∈ bin β δ n (Y i) := by
  obtain ⟨s,_,hf,hc⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).finite_cover_balls hδ
  let _ := hf.fintype
  refine ⟨Mesh k → s,inferInstance,fun i j => (i j).val,?_⟩
  intro β n w hw
  have hh (j : Mesh k) : ∃ b : s, |q w (locate k j)-b.val| ≤ δ := by
    obtain ⟨b,hb,hb'⟩ := Set.mem_iUnion₂.mp
      (hc (show q w (locate k j) ∈ Set.Icc (-1:ℝ) 1 from abs_le.mp (q_bd _ _)))
    exact ⟨⟨b,hb⟩,(Real.dist_eq _ _ ▸ Metric.mem_ball.mp hb' : |q w (locate k j)-b| < δ).le⟩
  choose i hi using hh
  exact ⟨i,hw,hi⟩

theorem raw_deviation (hn : 0 < n) {b u : ℝ} (h : |b/(n:ℝ)-u| ≤ δ) :
    |b-n*u| ≤ n*δ := by
  have he := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
  rw [show b-n*u = n*(b/(n:ℝ)-u) by rw [mul_sub,mul_div_cancel₀ _ (by positivity)],
    abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  exact he

theorem Cond.in_bin {E : Set (Paths n)} (a : Cond μ E h)
    {y : Mesh k → ℝ} (he : E ⊆ bin β δ n y) (p : ℕ) (w : Paths n) (hw : w ∈ E) :
    |actionCov p β w w/2-n*energyP p β (changeLaw μ h)| ≤ n*modulusE β p δ := by
  have := a.den.prob
  refine grid_estimate _ p a.size w ?_ (he hw).1
    (a.bound (site_B β (err_joint k)) fun _ hw' => (he hw').1)
  intro j
  have hh : |corr (changeLaw μ h) (locate k j)-y j| ≤ δ :=
    a.deviation (pair_site _) (fun v hv => raw_deviation a.size ((he hv).2 j))
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ (y j) _).trans ((add_le_add ((he hw).2 j) hh).trans_eq (two_mul _).symm)

theorem cell_cost (hβ : 0 ≤ β) (hn : 0 < n) (p : ℕ) {b : ℝ}
    {E : Set (Paths n)} (he : MeasurableSet E)
    (hs : ∀ {g}, Cond μ E g → energyP p β (changeLaw μ g)-entropy μ g ≤ b)
    {y : Mesh k → ℝ} (hc : E ⊆ bin β δ n y) :
    integralZ μ p β E ≤ Real.exp (n*(b+modulusE β p δ)) := by
  rcases (measureReal_nonneg (μ:=law μ n) (s:=E)).eq_or_lt with hz|hz
  · rw [integralZ,Measure.restrict_eq_zero.mpr
      ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz.symm),integral_zero_measure]
    exact (Real.exp_pos _).le
  obtain ⟨g,a⟩ := conditional hn he hz
  let A := energyP p β (changeLaw μ g)
  have hs := hs a
  have ht := setIntegral_mono_on (f:=weight p β)
    (g:=fun _ => Real.exp (n*(A+modulusE β p δ)))
    ((weight_B n p hβ).int (law μ n)).integrableOn (integrable_const _).integrableOn he
    (fun w hw => Real.exp_le_exp.mpr (by
      unfold A; linarith [(abs_le.mp (a.in_bin hc p w hw)).2]))
  rw [setIntegral_const,smul_eq_mul] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_right a.cost (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)]

theorem cell_upper (hβ : 0 ≤ β) (hn : 0 < n) (p : ℕ)
    {E : Set (Paths n)} (he : MeasurableSet E) {u : ℝ} (hu : u < r)
    (hb : E ⊆ blBall μ code u n) {y : Mesh k → ℝ} (hc : E ⊆ bin β δ n y) :
    integralZ μ p β E ≤ Real.exp (n*(best μ p β r+modulusE β p δ)) := by
  apply cell_cost hβ hn p he _ hc
  intro g a
  exact le_csSup (score_bound _ _ _ _) ⟨g,a.den,a.fits hu hb,rfl⟩
end Paper3.Lap
