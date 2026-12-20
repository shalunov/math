module
public import SKBondSelected

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

def timeMean (β : ℝ) (i : Fin n) (p : History n) := ∫ t, spin p i (β*t) ∂clock
def staticCoord (β : ℝ) (z : Replicas n) := ∫ y, crossQ β z.1 z.2 y ∂clock2

theorem mean_tame (β : ℝ) (i : Fin n) : Tame (timeMean β i) :=
  tame_avg (F:=fun z : History n × ℝ => spin z.1 i (β*z.2))
    ⟨(spin_joint n i).comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)),
      1,fun _ => (abs_spin ..).le⟩ clock

theorem mean_abs (β : ℝ) (i : Fin n) (p : History n) : |timeMean β i p| ≤ 1 := by
  rw [timeMean,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=1) ?_).trans_eq (by simp)
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_spin]

theorem static_formula (β : ℝ) (z : Replicas n) :
    staticCoord β z = (∑ i, timeMean β i z.1 * timeMean β i z.2) / n := by
  let f := fun (p : History n) (i : Fin n) (t : ℝ) => spin p i (β*t)
  have a (p : History n) (i : Fin n) : Integrable (f p i) clock :=
    tame_int (tame_row (F:=fun z : History n × ℝ => spin z.1 i (β*z.2))
      ⟨(spin_joint n i).comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)),
        1,fun _ => (abs_spin ..).le⟩ p)
  change (∫ y, (∑ i, f z.1 i y.1 * f z.2 i y.2) / n ∂clock2) = _
  rw [integral_div,integral_finsetSum _ fun i _ => (a z.1 i).mul_prod (a z.2 i)]
  exact congrArg (· / (n:ℝ)) (sum_congr rfl fun i _ => integral_prod_mul (f z.1 i) (f z.2 i))

theorem static_tame (β : ℝ) (n : ℕ) : Tame (staticCoord (n:=n) β) :=
  tame_avg (two_clock_tame β n) clock2

theorem static_abs (β : ℝ) (z : Replicas n) : |staticCoord β z| ≤ 1 := by
  rw [staticCoord,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=1) ?_).trans_eq (by simp)
  exact Eventually.of_forall fun _ => by rw [Real.norm_eq_abs];exact cross_cap ..

theorem static_identity (β : ℝ) (z : Replicas n) :
    nonstaticSq β z = ‖Rblock β z.1 z.2‖^2 - staticCoord β z ^ 2 := by
  rw [nonstaticSq,var_expand clock2 (f:=crossQ β z.1 z.2) (tame_row (two_clock_tame β n) z),
    ← cross_norm]
  rfl

theorem scalar_error (d : Cube n → ℝ) (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) :
    let μ := gibbsLoops d Γ β
    (∫ z, ‖Rblock β z.1 z.2‖^2 ∂μ.prod μ) - (∫ z, staticCoord β z^2 ∂μ.prod μ)
      ∈ Set.Icc 0 (2*Γ*β/(3*n)) := by
  let μ := gibbsLoops d Γ β
  have : IsProbabilityMeasure μ := gibbs_probability d hg hb.le
  have a : Tame (fun z : Replicas n => ‖Rblock β z.1 z.2‖^2) := by
    simp_rw [cross_norm]
    exact tame_avg (tame_sq (two_clock_tame β n)) clock2
  have e : (∫ z, nonstaticSq β z ∂μ.prod μ) =
      (∫ z, ‖Rblock β z.1 z.2‖^2 ∂μ.prod μ) - (∫ z, staticCoord β z^2 ∂μ.prod μ) := by
    simp_rw [static_identity]
    rw [integral_sub (tame_int a) (tame_int (tame_sq (static_tame β n)))]
  dsimp only
  rw [← e]
  exact ⟨integral_nonneg (nonstatic_nonneg β),two_replica_l2 hn d hg hb⟩

-- REPORTS
end SK
end
end
#check SK.mean_tame
#print axioms SK.mean_tame
#check SK.mean_abs
#print axioms SK.mean_abs
#check SK.static_formula
#print axioms SK.static_formula
#check SK.static_tame
#print axioms SK.static_tame
#check SK.static_abs
#print axioms SK.static_abs
#check SK.static_identity
#print axioms SK.static_identity
#check SK.scalar_error
#print axioms SK.scalar_error
