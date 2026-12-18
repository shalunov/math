module

public import Paper3.GridEnergy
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

def Fits (μ ν : Measure Loop) (r : ℝ) := ∃ u : ℝ, u < r ∧
  ∀ f : (ℕ → ℝ) → ℝ, Test f → |avg ν (f ∘ code) - avg μ (f ∘ code)| ≤ u
def scores (μ : Measure Loop) (p : ℕ) (β r : ℝ) :=
  {v : ℝ | ∃ h, Density μ h ∧ Fits μ (changeLaw μ h) r ∧
    v = energyP p β (changeLaw μ h)-entropy μ h}
def best (μ : Measure Loop) (p : ℕ) (β r : ℝ) := sSup (scores μ p β r)
def region (μ : Measure Loop) (p : ℕ) (β r : ℝ) (n : ℕ) :=
  integralZ μ p β (blBall μ code r n)

theorem baseline (μ : Measure Loop) [IsProbabilityMeasure μ] (p : ℕ) (β : ℝ) (hr : 0 < r) :
    energyP p β μ ∈ scores μ p β r := by
  refine ⟨fun _ => 1,unit_density μ,?_,?_⟩
  · refine ⟨0,hr,fun f _ => ?_⟩
    have := (unit_density μ).prob
    simp [avg,(unit_density μ).change]
  have hh : corr (changeLaw μ (fun _ => 1)) = corr μ := by
    funext z; simp [corr,(unit_density μ).change]
  simp [energyP,hh,entropy]

theorem score_bound (μ : Measure Loop) [IsProbabilityMeasure μ] (p : ℕ) (β r : ℝ) :
    BddAbove (scores μ p β r) := by
  refine ⟨(area β).real Set.univ/4,?_⟩
  rintro v ⟨h,hd,_,rfl⟩
  have := hd.prob
  exact (sub_le_self _ hd.nonneg).trans ((abs_le.mp (energy_abs p β _)).2)

theorem base_bound (μ : Measure Loop) [IsProbabilityMeasure μ] (p : ℕ) (β : ℝ) (hr : 0 < r) :
    -((area β).real Set.univ/4) ≤ best μ p β r :=
  (abs_le.mp (energy_abs p β μ)).1.trans
    (le_csSup (score_bound μ p β r) (baseline μ p β hr))

theorem Cond.fits {E : Set (Paths n)} (a : Cond μ E h)
    (hr : δ < r) (he : E ⊆ blBall μ code δ n) : Fits μ (changeLaw μ h) r := by
  have := a.den.prob
  refine ⟨δ,hr,?_⟩
  intro f hf
  rw [avg,probReal_univ,div_one]
  have hb : B (f ∘ code) := B.of_bound (hf.2.continuous.measurable.comp code_meas) fun _ => hf.1 _
  apply a.deviation hb
  intro w hw
  obtain ⟨u,hu,hg⟩ := he hw
  exact (hg f hf).trans (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _))

theorem region_inner (μ : Measure Loop) [IsProbabilityMeasure μ] (p : ℕ) (hβ : 0 ≤ β)
    (r : ℝ) (n : ℕ) {b : ℝ} (h : ∀ u, u < r → region μ p β u n ≤ b) :
    region μ p β r n ≤ b := by
  let R (j : ℕ) := r - 1/(j+1:ℝ)
  let A j := blBall μ code (R j) n
  have ha : Monotone A := by
    intro i j hij w hw
    obtain ⟨u,hu,hh⟩ := hw
    exact ⟨u,hu.trans_le (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hij) 1)) _),hh⟩
  have ht : Tendsto R atTop (𝓝 r) := by
    simpa [R] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_sub r
  have hu : ⋃ j, A j = blBall μ code r n := by
    ext w
    constructor
    · intro hw
      obtain ⟨j,u,he,hg⟩ := Set.mem_iUnion.mp hw
      exact ⟨u,he.trans_le (sub_le_self _ (by positivity)),hg⟩
    rintro ⟨u,he,hg⟩
    obtain ⟨j,hj⟩ := (ht.eventually_const_lt he).exists
    exact Set.mem_iUnion.mpr ⟨j,u,hj,hg⟩
  have hh := tendsto_setIntegral_of_monotone (fun j => bl_meas μ code_meas (R j) n) ha
    ((weight_B n p hβ).int (law μ n)).integrableOn
  rw [hu] at hh
  exact le_of_tendsto hh (Eventually.of_forall fun j => h (R j) (sub_lt_self _ (by positivity)))
end Paper3.Lap
