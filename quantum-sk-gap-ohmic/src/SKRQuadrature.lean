module
public import SKRRatio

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

variable {l : ℕ} {J : Sample n}

def drawSquare (μ : Measure P) (f g : P → ℝ) (z : Fin l → P) :=
  (drawRatio f g z - (∫ y, f y ∂μ) / (∫ y, g y ∂μ))^2

theorem draw_square_core [NeZero l] (u : Tame f) (v : Tame g)
    (e : ∀ p, |f p| ≤ g p) (b : ∀ p, 0 < g p) (h : 1 ≤ ∫ p, g p ∂μ) :
    Tame (drawSquare (l:=l) μ f g) ∧
    (∫ z, drawSquare μ f g z ∂iidPaths μ l) ≤ 4*(∫ p, g p ^ 2 ∂μ)/l := by
  have w : Tame (drawSquare (l:=l) μ f g) :=
    tame_sq (tame_sub (draw_ratio_core u v e b).1 (tame_const _))
  refine ⟨w,?_⟩
  have r := tame_int (μ:=iidPaths μ l) (tame_sq (tame_sub (drawMean_tame u l)
    (tame_const (∫ y, f y ∂μ))))
  have s := tame_int (μ:=iidPaths μ l) (tame_sq (tame_sub (drawMean_tame v l)
    (tame_const (∫ y, g y ∂μ))))
  refine (integral_mono (tame_int w) ((r.add s).const_mul 2)
    (fun z => ratio_error (draw_dom e z) (draw_positive b z) h)).trans ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add r s]
  have a : (∫ p, f p ^ 2 ∂μ) ≤ ∫ p, g p ^ 2 ∂μ :=
    integral_mono (tame_int (tame_sq u)) (tame_int (tame_sq v))
      (fun p => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (e p) _)
  have c := (empirical_variance (m:=l) (μ:=μ) u).trans
    (div_le_div_of_nonneg_right a (Nat.cast_nonneg _))
  have d := empirical_variance (m:=l) (μ:=μ) v
  unfold drawMeanOf
  rw [mul_div_assoc]
  linarith

theorem draw_test_core [NeZero l] (v : Tame g) (u : Measurable f)
    (b : ∀ p, 0 < g p) (h : 1 ≤ ∫ p, g p ∂μ) (e : ∀ p, |f p| ≤ 1) :
    Tame (drawSquare (l:=l) μ (fun p => g p * f p) g) ∧
    (∫ z, drawSquare μ (fun p => g p * f p) g z ∂iidPaths μ l) ≤ 4*(∫ p, g p ^ 2 ∂μ)/l := by
  apply draw_square_core (tame_mul v ⟨u,1,e⟩) v _ b h
  intro p
  rw [abs_mul,abs_of_pos (b p)]
  exact mul_le_of_le_one_right (b p).le (e p)

-- REPORTS
end SK
end
end
#check SK.draw_square_core
#print axioms SK.draw_square_core
#check SK.draw_test_core
#print axioms SK.draw_test_core
