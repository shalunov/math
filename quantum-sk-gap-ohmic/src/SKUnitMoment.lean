module
public import SKUnitJoint

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}

def diagonalMoment (Γ β : ℝ) (n : ℕ) :=
  ∫ g : Sample n, (∫ p, ‖Qblock β p‖^2 ∂gibbsLoops (energy g) Γ β) ∂disorder n

def unitMoment (Γ : ℝ) (hb : 0 < β) (z : GridSpace β) :=
  ∫ y, (unitProfile Γ hb z y)^2 ∂clock2

theorem sq_cap {x : ℝ} (h : |x| ≤ 1) : ‖x^2‖ ≤ 1 := by
  rw [norm_pow,Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) h

theorem norm_joint_int (hl : GridLimit hg hb μ) :
    Integrable (fun x : GridSpace β × (ℝ × ℝ) => unitProfile Γ hb x.1 x.2 ^ 2)
      ((μ : Measure _).prod clock2) := by
  apply Integrable.of_bound ((unit_joint Γ hb).pow_const 2).aestronglyMeasurable 1
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (grid_good hl),
    Measure.quasiMeasurePreserving_snd.ae ae_clock] with x hx hy
  exact sq_cap (abs_le.mpr (profile_bound hg hx
    (time_gap (clock_duration hb hy.1) (clock_duration hb hy.2))))

theorem unit_integrable (hl : GridLimit hg hb μ) :
    Integrable (unitMoment Γ hb) (μ : Measure _) := (norm_joint_int hl).integral_prod_left

theorem norm_fubini (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) :
    diagonalMoment Γ β n =
      ∫ y, (∫ p, (crossQ β p p y)^2 ∂annealed n Γ β) ∂clock2 := by
  have := annealed_prob hg hb.le n
  have a : Integrable (Function.uncurry (fun p y => (crossQ β p p y)^2))
      ((annealed n Γ β).prod clock2) :=
    Integrable.of_bound ((cross_joint n β).pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => sq_cap (cross_cap ..))
  rw [← integral_integral_swap a,annealed_integral hg hb.le (f := fun p => ∫ y, (crossQ β p p y)^2 ∂clock2) a.integral_prod_left]
  simp only [diagonalMoment,Qblock,cross_norm]

theorem norm_passage (hN : Tendsto N atTop atTop)
    (l : Tendsto (fun k => gridLaw hg hb (N k)) atTop (𝓝 μ)) :
    Tendsto (fun k => diagonalMoment Γ β (N k)) atTop
      (𝓝 (∫ z, unitMoment Γ hb z ∂(μ : Measure _))) := by
  have hl : GridLimit hg hb μ := ⟨N,hN,l⟩
  have hp (n : ℕ) := annealed_prob hg hb.le n
  have e : (∫ z, unitMoment Γ hb z ∂(μ : Measure _)) =
      ∫ y, (∫ z, (unitProfile Γ hb z y)^2 ∂(μ : Measure _)) ∂clock2 :=
    integral_integral_swap (f := fun z y => unitProfile Γ hb z y ^ 2) (norm_joint_int hl)
  simp_rw [norm_fubini hg hb,e]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro k
    exact ((cross_joint (N k) β).pow_const 2).stronglyMeasurable.integral_prod_left.aestronglyMeasurable
  · exact integrable_const _
  · intro k
    filter_upwards with y
    simpa only [probReal_univ,one_mul] using
      norm_integral_le_of_norm_le_const (μ := annealed (N k) Γ β)
        (f := fun p => (crossQ β p p y)^2) (Eventually.of_forall fun _ => sq_cap (cross_cap ..))
  filter_upwards [ae_clock] with y hy
  have s := joint_tests (fun _ : Unit => β*y.1) (fun _ => β*y.2) hN l
    (fun _ => clock_duration hb hy.1) (fun _ => clock_duration hb hy.2)
    ((continuous_apply ()).pow 2)
  refine s.congr fun k => ?_
  symm
  exact annealed_integral hg hb.le (f := fun p => (crossQ β p p y)^2)
    (Integrable.of_bound (((Q_meas _ _ _).pow_const 2)).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => sq_cap (cross_cap ..)))

-- REPORTS
end SK
end
end
#check SK.sq_cap
#print axioms SK.sq_cap
#check SK.norm_joint_int
#print axioms SK.norm_joint_int
#check SK.unit_integrable
#print axioms SK.unit_integrable
#check SK.norm_fubini
#print axioms SK.norm_fubini
#check SK.norm_passage
#print axioms SK.norm_passage
