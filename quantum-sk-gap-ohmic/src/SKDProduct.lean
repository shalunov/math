module
public import SKDCylinder

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

def jointWeight (d : ℕ) (f : P → ℝ) (x : Fin d → P) := ∏ i, f (x i)

theorem usable_panel (u : usableWeight μ f) (d : ℕ) :
    usableWeight (Measure.pi (fun _ : Fin d => μ)) (jointWeight d f) := by
  refine ⟨Finset.measurable_prod _ (fun i _ => u.1.comp (measurable_pi_apply i)),
    Integrable.fintype_prod (f:=fun _ => f) (fun _ => u.2.1),?_⟩
  have h : ∀ᵐ x ∂Measure.pi (fun _ : Fin d => μ), ∀ i, 1 ≤ f (x i) :=
    Measure.ae_le_pi (μ:=fun _ : Fin d => μ) (f:=fun _ _ => (1:ℝ)) (f':=fun _ => f) (fun _ => u.2.2)
  filter_upwards [h] with x a
  exact Finset.one_le_prod₀ (fun i _ => a i)

theorem product_draw (u : usableWeight μ f) (d : ℕ) :
    Measure.pi (fun _ : Fin d => weightedDraw μ f) =
      weightedDraw (Measure.pi (fun _ : Fin d => μ)) (jointWeight d f) := by
  have := weight_normalized u
  have := weight_normalized (usable_panel u d)
  apply Measure.pi_eq
  intro s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_ne_top (fun _ _ => measure_ne_top _ _))).mp
  rw [ENNReal.toReal_prod]
  change (weightedDraw _ _).real _ = ∏ i, (weightedDraw μ f).real (s i)
  rw [weight_set (usable_panel u d) (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi]
  simp_rw [fun i => weight_set u (hs i)]
  unfold jointWeight
  rw [integral_fintype_prod_eq_prod (fun _ : Fin d => f),
    integral_fintype_prod_eq_prod (fun _ : Fin d => f),Finset.prod_div_distrib]

theorem panel_normalization (u : usableWeight μ f) (G : (Fin d → P) → ℝ) :
    (∫ x, G x ∂Measure.pi (fun _ : Fin d => weightedDraw μ f)) =
      (∫ x, jointWeight d f x * G x ∂Measure.pi (fun _ : Fin d => μ)) / (∫ z, f z ∂μ)^d := by
  rw [product_draw u,weight_integral (usable_panel u d)]
  congr 1
  unfold jointWeight
  rw [integral_fintype_prod_eq_pow,Fintype.card_fin]

-- REPORTS
end SK
end
end
#check SK.usable_panel
#print axioms SK.usable_panel
#check SK.product_draw
#print axioms SK.product_draw
#check SK.panel_normalization
#print axioms SK.panel_normalization
