module
public import SKMVariationIntegral

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {z : ↥Band} {hb : 0 < β}

open ScalarCascade
open scoped ProbabilityTheory
variable {α : Measure ↥Band} {S : ℝ → ℝ} {u : ↥Band}

variable {g : ℝ → ℝ → ℝ} {η : ℝ → ProbabilityMeasure ℝ} {r₀ : ℝ}

theorem move_square [IsProbabilityMeasure α] (u : ↥Band) (p : t ∈ Set.Icc (0:ℝ) 1) :
    (∫ y, y.val^2 ∂pointMove α u t) =
      (1-t)*(∫ y, y.val^2 ∂α) + t*u.val^2 := by
  have i := compact_int α (show Continuous (fun y : ↥Band => y.val^2) by fun_prop)
  have i' := compact_int (Measure.dirac u) (show Continuous (fun y : ↥Band => y.val^2) by fun_prop)
  rw [pointMove,integral_add_measure (i.smul_measure ENNReal.ofReal_ne_top)
    (i'.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    integral_dirac,smul_eq_mul,smul_eq_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr p.2),
    ENNReal.toReal_ofReal p.1]

theorem potential_linear (hS : Continuous S) (r : ℝ) :
    scalarPotential (fun t => S t + t) r = scalarPotential S r + (1-r^2)/2 := by
  unfold scalarPotential
  simp only [add_sub_cancel_right]
  rw [intervalIntegral.integral_sub (f:=S) (g:=fun x : ℝ => x) (hS.intervalIntegrable _ _)
    (continuous_id.intervalIntegrable _ _),integral_id]
  ring

theorem transport_cost [IsProbabilityMeasure α] (h : ∀ᵐ y ∂α, 0 ≤ y.val)
    (hS : Continuous S) (hu : 0 ≤ u.val) :
    (∫ t, ((if u.val ≤ t then 1 else 0) - lawMass α t) * S t ∂clock)
      + (u.val^2 - ∫ y, y.val^2 ∂α)/2 =
    scalarPotential S u.val - ∫ y, scalarPotential S y.val ∂α := by
  have e := potential_variation (S:=fun t => S t + t) h (by fun_prop) hu
  simp only [add_sub_cancel_right,potential_linear hS] at e
  have i := compact_int α ((continuous_iff_continuousAt.mpr fun y =>
    (potential_deriv hS y).continuousAt).comp continuous_subtype_val)
  have j := compact_int α (show Continuous (fun y : ↥Band => y.val^2) by fun_prop)
  rw [integral_add (f:=fun y : ↥Band => scalarPotential S y.val) (g:=fun y => (1-y.val^2)/2) i (((integrable_const (1:ℝ)).sub j).div_const 2),
    integral_div,integral_sub (integrable_const _) j,integral_const,probReal_univ,one_smul] at e
  linarith only [e]

def TransportVariation (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (S : ℝ → ℝ) :=
  ∀ u : ↥Band, 0 ≤ u.val → ∃ P : ℝ → ℝ,
    (∀ e ∈ Set.Icc (0:ℝ) 1, Tendsto (numeratorSteps Γ β X (pointMove α u e)) atTop (𝓝 (P e))) ∧
    HasDerivWithinAt P (β^2/2 * ∫ t, ((if u.val ≤ t then 1 else 0) - lawMass α t) * S t ∂clock)
      (Set.Icc (0:ℝ) 1) 0

theorem price_transport [IsProbabilityMeasure α] (a : AdmissibleTop hb D α z) (hS : Continuous S)
    (v : TransportVariation Γ β X α S) : PointVariation Γ β X α S := by
  intro u hu
  obtain ⟨P,hP,dP⟩ := v u hu
  let M := ∫ y, y.val^2 ∂α
  refine ⟨fun e => P e + β^2/4*((1-e)*M + e*u.val^2),?_,?_⟩
  · intro e he
    have := move_prob (α:=α) u he
    have i := unround_penalty (move_positive a hu e)
    rw [move_square u he] at i
    refine ((hP e he).add (i.const_mul (β^2/4))).congr' ?_
    filter_upwards with k
    rw [scalar_price]
  have r := (((((hasDerivAt_id' (0:ℝ)).const_sub 1).mul_const M).add
    ((hasDerivAt_id' (0:ℝ)).mul_const (u.val^2))).const_mul (β^2/4))
  have b : ∀ᵐ y ∂α, 0 ≤ y.val := by
    filter_upwards [Measure.support_mem_ae] with y h
    exact (a.2.1 y h).1
  rw [← transport_cost b hS hu]
  convert dP.add r.hasDerivWithinAt using 1 <;> try rfl
  unfold M
  ring

-- REPORTS
end SK
end
end
#check SK.move_square
#print axioms SK.move_square
#check SK.potential_linear
#print axioms SK.potential_linear
#check SK.transport_cost
#print axioms SK.transport_cost
#check SK.price_transport
#print axioms SK.price_transport
