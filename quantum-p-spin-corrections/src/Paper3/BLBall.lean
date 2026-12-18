module

public import Paper3.TestNet
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
open Interp Thermo
variable {μ : Measure Loop} [IsFiniteMeasure μ] {δ : ℝ}
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {φ : Loop → X}

def inside (m : (X → ℝ) → ℝ) (δ : ℝ) (n : ℕ) :=
  {x : Fin n → X | ∃ r : ℝ, r < δ ∧ ∀ f, Test f →
    |(∑ i, f (x i)) - n*m f| ≤ n*r}

def blBall (μ : Measure Loop) (φ : Loop → X) (δ : ℝ) (n : ℕ) :=
  {ω : Paths n | (φ ∘ ω) ∈ inside (fun f => avg μ (f ∘ φ)) δ n}

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem inside_open (m : (X → ℝ) → ℝ) (δ : ℝ) (n : ℕ) : IsOpen (inside m δ n) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨r,hr,hx⟩
  let q := (δ-r)/2
  refine ⟨q,half_pos (sub_pos.mpr hr),?_⟩
  intro y hy
  refine ⟨q+r,by unfold q;linarith,?_⟩
  intro f hf
  have hh : |(∑ i, f (y i)) - ∑ i, f (x i)| ≤ n*q := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, q := by
        apply sum_le_sum
        intro i _
        have he := hf.2.dist_le_mul (y i) (x i)
        rw [Real.dist_eq,NNReal.coe_one,one_mul] at he
        exact he.trans ((dist_le_pi_dist y x i).trans (Metric.mem_ball.mp hy).le)
      _ = _ := by simp
  rw [mul_add]
  exact (abs_sub_le _ (∑ i, f (x i)) _).trans (add_le_add hh (hx _ hf))

theorem bl_meas (μ : Measure Loop) (hφ : Measurable φ) (δ : ℝ) (n : ℕ) :
    MeasurableSet (blBall μ φ δ n) :=
  (inside_open _ δ n).measurableSet.preimage
    (show Measurable (fun ω : Paths n => φ ∘ ω) from measurable_pi_lambda _
      fun i => hφ.comp (measurable_pi_apply i))

omit [IsFiniteMeasure μ] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem ball_of_upper {r : ℝ} (hr : r < δ) (hn : 0 < n)
    (ω : Paths n) (h : ∀ f, Test f → sampleAvg (f ∘ φ) ω ≤ avg μ (f ∘ φ)+r) :
    ω ∈ blBall μ φ δ n := by
  have hh (f) (hf : Test f) : (∑ i, f (φ (ω i))) ≤ (avg μ (f ∘ φ)+r)*n :=
    (div_le_iff₀ (by positivity : (0:ℝ)<n)).mp (h _ hf)
  refine ⟨r,hr,?_⟩
  intro f hf
  have hg : Test (fun x => -f x) :=
    ⟨fun x => by rw [abs_neg];exact hf.1 x,hf.2.neg⟩
  have hi := hh _ hg
  rw [sum_neg_distrib,show avg μ ((fun x => -f x) ∘ φ) = -avg μ (f ∘ φ) by
    simp only [avg,Function.comp_def,integral_neg,neg_div]] at hi
  simp only [Function.comp_apply]
  exact abs_le.mpr ⟨by linarith,by linarith [hh _ hf]⟩

theorem free_tail (hm : 0 < μ.real Set.univ) (hφ : Measurable φ) (hδ : 0 < δ) :
    ∃ I : ℝ, 0 < I ∧ ∀ᶠ n in atTop,
      (law μ n).real (blBall μ φ δ n)ᶜ ≤ Real.exp (n*(Real.log (μ.real Set.univ)-I)) := by
  let q := δ/8
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨ι,_,_,F,hF,hc⟩ := test_net hm hφ hq
  apply finite_tests hm hF hq
  intro n hn ω hω
  by_contra! h
  apply hω
  refine ball_of_upper (by unfold q; linarith : 7*q < δ) hn ω ?_
  intro f hf
  obtain ⟨i,hi,hg⟩ := hc f hf
  have he : sampleAvg (f ∘ φ) ω ≤ sampleAvg (F i) ω :=
    div_le_div_of_nonneg_right (sum_le_sum (fun j _ => hi _)) (Nat.cast_nonneg _)
  linarith [h i]
end Paper3.Cut
