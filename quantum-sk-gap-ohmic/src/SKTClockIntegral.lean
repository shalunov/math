module
public import SKTCdf

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


def clockDensity (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (u : ↥Band) (k : ℕ) (t : ℝ) :=
  let i := clockIndex k t
  (directionCell k i u - slabMass α k i)*meshWeight Γ β X α k i

theorem clock_density_integral [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (u : ↥Band) (k : ℕ) :
    β^2/2 * (∫ t, clockDensity Γ β X α u k t ∂clock) = meshClock Γ β X α u k := by
  rw [clock_weights hg hb X u k]
  let w := fun i => (directionCell k i u - slabMass α k i)*meshWeight Γ β X α k i
  change β^2/2 * (∫ t, w (clockIndex k t) ∂clock) = _
  rw [step_integral,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold w directionCell
  rw [div_pow,Real.sq_sqrt (by positivity)]
  ring

theorem density_bound [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (u : ↥Band) (k : ℕ) (t : ℝ) :
    ‖clockDensity Γ β X α u k t‖ ≤ 1 := by
  have b := weight_unit (α:=α) hg hb X k (clockIndex k t)
  have m : slabMass α k (clockIndex k t) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨measureReal_nonneg,measureReal_le_one⟩
  unfold clockDensity
  dsimp only
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg b.1]
  apply (mul_le_of_le_one_right (abs_nonneg _) b.2).trans
  rw [abs_le]
  unfold directionCell
  split_ifs <;> constructor <;> linarith [m.1,m.2]

theorem price_clock_pair [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    {S : ℝ → ℝ} {φ : ℕ → ℕ} (p : Tendsto φ atTop atTop)
    (l : ∀ᵐ t ∂clock, Tendsto (fun n => meshWeight Γ β X α (φ n) (clockIndex (φ n) t))
      atTop (𝓝 (S t))) (u : ↥Band) :
    priceRate Γ β X α u = clockPair β α S u := by
  apply tendsto_nhds_unique ((mesh_clock_converges hg hb X u).comp p)
  have v : Tendsto (fun n => ∫ t, clockDensity Γ β X α u (φ n) t ∂clock) atTop
      (𝓝 (∫ t, ((if u.val ≤ t then 1 else 0) - lawMass α t)*S t ∂clock)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1) _ (integrable_const _)
      (fun n => Eventually.of_forall (density_bound hg hb X u (φ n)))
    · filter_upwards [l,ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))]
        with t y h
      exact ((((direction_limit h.1.le u).sub (cdf_limit (α:=α) h.1.le)).comp p).mul y)
    intro n
    exact ((measurable_of_countable (fun i => (directionCell (φ n) i u - slabMass α (φ n) i)*
      meshWeight Γ β X α (φ n) i)).comp (cell_index_meas _)).aestronglyMeasurable
  exact (v.const_mul (β^2/2)).congr' (Eventually.of_forall fun n =>
    clock_density_integral hg hb X u _)

-- REPORTS
end SK
end
end
#check SK.clock_density_integral
#print axioms SK.clock_density_integral
#check SK.density_bound
#print axioms SK.density_bound
#check SK.price_clock_pair
#print axioms SK.price_clock_pair
