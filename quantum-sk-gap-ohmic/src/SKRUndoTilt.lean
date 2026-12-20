module
public import SKRDeletedDensity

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

variable {z : Fin m → Duo n 1}

def averagedRow (Γ β : ℝ) (J : Sample n) (z : Fin m → Duo n 1) :=
  ∫ g, rowDensity Γ β J g z ∂white (Fin n)

theorem rowD_meas (hg : 0 ≤ Γ) (hb : 0 < β) (J : Sample n) (m : ℕ) :
    Measurable (Function.uncurry (rowDensity (m:=m) Γ β J)) := by
  have := pair_before_prob hg hb J
  exact (joint_row_action β n m).exp.div ((rowZ_meas Γ β J m).comp measurable_fst)

theorem rowD_tame (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (J : Sample n) (m : ℕ) :
    Tame (averagedRow (m:=m) Γ β J) := by
  refine ⟨(rowD_meas hg hb J m).stronglyMeasurable.integral_prod_left'.measurable,
    Real.exp (rowBudget m β),fun z => ?_⟩
  obtain ⟨a,b⟩ := (deleted_density hg hb hn J z).2
  exact abs_le.mpr ⟨le_trans ((neg_nonpos.mpr (Real.exp_pos _).le).trans (Real.exp_pos _).le) a,b⟩

theorem rowD_prod (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (J : Sample n) (m : ℕ) :
    Integrable (Function.uncurry (rowDensity (m:=m) Γ β J))
      ((white (Fin n)).prod (bathSample Γ β J m)) := by
  have := pair_before_prob hg hb J
  apply (integrable_prod_iff' (rowD_meas hg hb J m).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun z => (deleted_density hg hb hn J z).1,?_⟩
  apply (tame_int (rowD_tame hg hb hn J m)).congr
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with g
  exact (Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le
    (zero_le_one.trans (restore_many_floor hg hb J g m)))).symm

theorem undo_tilt (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (J : Sample n)
    (u : Measurable F) (v : ∀ p, |F p| ≤ 1) :
    exactReading Γ β J F =
      ∫ z, averagedRow Γ β J z * F (readMany m (stitch β) z) ∂bathSample Γ β J m := by
  have := pair_before_prob hg hb J
  let W := fun z => F (readMany m (stitch β) z)
  have w : Measurable W := u.comp (read_many_meas _ (stitch_m β))
  have a : Integrable (fun p : (Fin n → ℝ) × (Fin m → Duo n 1) =>
      rowDensity Γ β J p.1 p.2 * W p.2) ((white (Fin n)).prod (bathSample Γ β J m)) := by
    apply (rowD_prod hg hb hn J m).mono
    · exact ((rowD_meas hg hb J m).mul (w.comp measurable_snd)).aestronglyMeasurable
    filter_upwards with p
    simp only [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (v _)
  have r := integral_integral_swap (f:=fun g z => rowDensity Γ β J g z * W z) a
  simp only [integral_mul_const] at r
  refine Eq.trans ?_ r
  apply integral_congr_ae
  filter_upwards with g
  have q : rowZ Γ β J m g = (∫ p, restoreMass Γ β g p ∂deletedGibbs Γ β J)^m := by
    rw [rowZ,bathSample,many_mass,pair_normalize hg hb]
  simp only [jointSuccessor,rowDensity,div_mul_eq_mul_div,integral_div,q]
  rfl

-- REPORTS
end SK
end
end
#check SK.rowD_meas
#print axioms SK.rowD_meas
#check SK.rowD_tame
#print axioms SK.rowD_tame
#check SK.rowD_prod
#print axioms SK.rowD_prod
#check SK.undo_tilt
#print axioms SK.undo_tilt
