module
public import SKTClockSum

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


def directionCell (k i : ℕ) (u : ↥Band) : ℝ := if u.val < level k (i+1) then 1 else 0

theorem direction_integral [IsProbabilityMeasure α] (k i : ℕ) :
    Integrable (directionCell k i) α ∧ (∫ u, directionCell k i u ∂α) = slabMass α k i := by
  let A := {u : ↥Band | u.val < level k (i+1)}
  have m : MeasurableSet A := measurableSet_lt measurable_subtype_coe measurable_const
  rw [show directionCell k i = A.indicator (fun _ => (1:ℝ)) from by
    funext u; simp [directionCell,A,Set.indicator]]
  refine ⟨(integrable_const _).indicator m,?_⟩
  rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_one];rfl

theorem mesh_centered [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (k : ℕ) :
    Integrable (fun u => meshClock Γ β X α u k) α ∧ (∫ u, meshClock Γ β X α u k ∂α) = 0 := by
  let R := fun i (u : ↥Band) => (directionCell k i u-slabMass α k i) *
    ((β/Real.sqrt ((k:ℝ)+1))^2/2)*meshWeight Γ β X α k i
  have i (j) : Integrable (R j) α :=
    ((((direction_integral k j).1).sub (integrable_const _)).mul_const _).mul_const _
  have v : (fun u => meshClock Γ β X α u k) =
      fun u => ∑ j ∈ Finset.range (k+1), R j u := funext fun u => clock_weights hg hb X u k
  rw [v]
  refine ⟨integrable_finsetSum _ (fun j _ => i j),?_⟩
  rw [integral_finsetSum _ (fun j _ => i j)]
  apply Finset.sum_eq_zero
  intro j _
  unfold R
  rw [integral_mul_const,integral_mul_const,integral_sub (direction_integral k j).1
    (integrable_const _), (direction_integral k j).2]
  simp

theorem price_centered [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) :
    (∫ u, priceRate Γ β X α u ∂α) = 0 := by
  apply tendsto_nhds_unique (f:=fun k => ∫ u, meshClock Γ β X α u k ∂α) (l:=atTop)
  · exact tendsto_integral_of_dominated_convergence (fun _ => β^2)
      (fun k => (mesh_centered hg hb X k).1.aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall fun u => by rw [Real.norm_eq_abs]
                                                 exact mesh_clock_limit_bound hg hb X u k)
      (Eventually.of_forall fun u => mesh_clock_converges hg hb X u)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => (mesh_centered hg hb X k).2.symm)

-- REPORTS
end SK
end
end
#check SK.direction_integral
#print axioms SK.direction_integral
#check SK.mesh_centered
#print axioms SK.mesh_centered
#check SK.price_centered
#print axioms SK.price_centered
