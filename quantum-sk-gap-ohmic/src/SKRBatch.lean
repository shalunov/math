module
public import SKRQuadrature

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

variable {F : (Fin m → Rail (n+1)) → ℝ}
abbrev BathDraw (n m l : ℕ) := Fin l → Fin m → Duo n 1

def physicalBatch (β : ℝ) (g : Fin n → ℝ) (F : (Fin m → Rail (n+1)) → ℝ) (z : BathDraw n m l) :=
  let w := fun p => Real.exp (many (rowAction β g) p)
  drawRatio (fun p => w p * F (readMany m (stitch β) p)) w z

theorem batch_meas (β : ℝ) (l : ℕ) (u : Measurable F) :
    Measurable (fun t : (Fin n → ℝ) × BathDraw n m l => physicalBatch β t.1 F t.2) := by
  have e (i : Fin l) : Measurable (fun t : (Fin n → ℝ) × BathDraw n m l => t.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have w (i : Fin l) := ((joint_row_action β n m).comp (measurable_fst.prodMk (e i))).exp
  have f := u.comp (read_many_meas m (stitch_m β))
  simp only [physicalBatch,drawRatio,drawMeanOf]
  exact ((Finset.measurable_fun_sum _ fun i _ => (w i).mul (f.comp (e i))).div_const _).div
    ((Finset.measurable_fun_sum _ fun i _ => w i).div_const _)

theorem batch_cap [NeZero l] (β : ℝ) (g : Fin n → ℝ) (u : Measurable F) (v : ∀ p, |F p| ≤ 1)
    (z : BathDraw n m l) : |physicalBatch β g F z| ≤ 1 := by
  have k := tame_exp (many_tame m (row_action_tame β g))
  have f := pair_tame (r:=readMany m (stitch β)) (show Tame F from ⟨u,1,v⟩)
    (read_many_meas _ (stitch_m β))
  refine (draw_ratio_core (tame_mul k f) k ?_ (fun _ => Real.exp_pos _)).2 z
  intro p
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (v _)

theorem batch_variance [NeZero l] (hg : 0 ≤ Γ) (hb : 0 < β) (J : Sample n) (g : Fin n → ℝ)
    (u : Measurable F) (v : ∀ p, |F p| ≤ 1) :
    (∫ z, (physicalBatch β g F z - jointSuccessor Γ β J g F)^2 ∂iidPaths (bathSample Γ β J m) l)
      ≤ 4*rowSecond Γ β J m g/l := by
  have := pair_before_prob hg hb J
  have e := draw_test_core (l:=l) (tame_exp (many_tame m (row_action_tame β g)))
    (u.comp (read_many_meas m (stitch_m β))) (fun _ => Real.exp_pos _)
    (restore_many_floor hg hb J g m) (fun p => v _)
  have q : (∫ z, Real.exp (many (rowAction β g) z) ∂bathSample Γ β J m) =
      (∫ p, restoreMass Γ β g p ∂deletedGibbs Γ β J)^m :=
    (many_mass _ _ _).trans (congrArg (fun a => a^m) (pair_normalize hg hb J g))
  have w := e.2
  simp only [drawSquare,q] at w
  exact w

-- REPORTS
end SK
end
end
#check SK.batch_meas
#print axioms SK.batch_meas
#check SK.batch_cap
#print axioms SK.batch_cap
#check SK.batch_variance
#print axioms SK.batch_variance
