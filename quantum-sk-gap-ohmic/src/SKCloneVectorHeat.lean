module
public import SKCloneGroupSplit
public import SKClonePowerRecursion

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

variable {R : Type} [Fintype R]

/-- Actual independent above-split Gaussian heat step on the vector
    of fields for all clones, with the original single tree mass. -/
def cloneVectorHeat (m r : ℝ) (f : (R→ℝ)→ℝ) (y : R→ℝ) : ℝ :=
  if m=0 then ∫ g, f (fun a=>y a+r*g a) ∂white R
  else Real.log (∫ g,Real.exp (m*f (fun a=>y a+r*g a)) ∂white R)/m

private theorem clone_unit_to_real (f : ℝ→ℝ) (hf : Measurable f) :
    (∫ z : Unit→ℝ,f (z ()) ∂white Unit) = ∫ z,f z ∂gaussianReal 0 1 := by
  have e : MeasurePreserving (fun z : Unit→ℝ=>z ()) (white Unit) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Unit=>gaussianReal 0 1) ()
  rw [← e.map_eq,integral_map e.aemeasurable hf.aestronglyMeasurable]

theorem clone_independent_heat_exact (m r : ℝ) (f : R→ℝ→ℝ) (y : R→ℝ)
    (hf : ∀ a,Measurable (f a))
    (hI : ∀ a,Integrable (fun z=>f a (y a+r*z)) (gaussianReal 0 1))
    (hP : ∀ a,0<(∫ z,Real.exp (m*f a (y a+r*z)) ∂gaussianReal 0 1)) :
    cloneVectorHeat m r (fun x=>∑ a,f a (x a)) y = ∑ a,massStep m r (f a) (y a) := by
  have hm (a : R) : Measurable (fun z=>f a (y a+r*z)) :=
    (hf a).comp (measurable_const.add (measurable_const.mul measurable_id))
  by_cases h : m=0
  · simp only [cloneVectorHeat,massStep,h,if_true]
    have hi (a : R) : Integrable (fun g : R→ℝ=>f a (y a+r*g a)) (white R) :=
      (measurePreserving_eval (fun _ : R=>gaussianReal 0 1) a).integrable_comp_of_integrable (hI a)
    rw [integral_finsetSum _ (fun a _=>hi a)]
    apply Finset.sum_congr rfl
    intro a _
    have e : MeasurePreserving (fun g : R→ℝ=>g a) (white R) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : R=>gaussianReal 0 1) a
    calc
      (∫ g : R→ℝ,f a (y a+r*g a) ∂white R) = ∫ z,f a (y a+r*z) ∂gaussianReal 0 1 := by
        rw [← e.map_eq,integral_map e.aemeasurable (hm a).aestronglyMeasurable]
      _ = _ := (clone_unit_to_real _ (hm a)).symm
  · simp only [cloneVectorHeat,massStep,h,if_false]
    unfold white
    rw [clone_independent_group_log (gaussianReal 0 1) m h (fun a z=>f a (y a+r*z)) hP]
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    simpa only [white] using
      (clone_unit_to_real (fun z=>Real.exp (m*f a (y a+r*z)))
        ((measurable_const.mul (hm a)).exp)).symm

/-- Below the split, one actual common scalar Gaussian increment is
    shared by every clone. Scaling the mass by the clone count cancels
    the scaled common payoff before the next stage. -/
theorem clone_common_heat_exact {d : ℕ} (hd : 0<d) (m r y : ℝ) (f : ℝ→ℝ) :
    massStep (m/(d:ℝ)) r (fun x=>∑ _ : Fin d,f x) y =
      (d:ℝ)*massStep m r f y := by
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  exact clone_common_mass_step (d:ℝ) m r y (Nat.cast_ne_zero.mpr hd.ne') f

end SK
end
end
#print axioms SK.clone_independent_heat_exact
#print axioms SK.clone_common_heat_exact
