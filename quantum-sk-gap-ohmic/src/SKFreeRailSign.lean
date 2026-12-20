module
public import SKRailMGFVariance

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro Set Finset ProbabilityTheory
open scoped ENNReal Classical
namespace SK
namespace ProjectedOverlap

variable {n : ℕ}

def invertCube (x : Cube n) : Cube n := fun i=>!x i

def invertCubeEquiv (n : ℕ) : Cube n ≃ Cube n where
  toFun := invertCube
  invFun := invertCube
  left_inv x := by funext i; simp [invertCube]
  right_inv x := by funext i; simp [invertCube]

private theorem flip_invert (x : Cube n) (j : Fin n) :
    flip j (invertCube x)=invertCube (flip j x) := by
  funext i
  by_cases e : i=j <;> simp [Micro.flip,invertCube,e]

private theorem pathAt_invert (t : ℝ) (x : Cube n) (k : ℕ) (w : Tape n k) :
    pathAt t (invertCube x) k w = invertCube (pathAt t x k w) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [pathAt]
    split_ifs
    · rfl
    · rw [flip_invert,ih]

private theorem finish_invert (x : Cube n) (k : ℕ) (w : Tape n k) :
    finish (invertCube x) k w = invertCube (finish x k w) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [finish]
    rw [flip_invert,ih]

private theorem closed_weight_invert (Γ β : ℝ) (x : Cube n) (k : ℕ) :
    closedWeight 0 Γ β (invertCube x) k=closedWeight 0 Γ β x k := by
  funext w
  have he : (finish (invertCube x) k w = invertCube x) ↔ finish x k w = x := by
    rw [finish_invert]
    exact (invertCubeEquiv n).injective.eq_iff
  simp only [closedWeight,he]
  split
  · by_cases h : valid β 0 k w
    · rw [density_formula _ h,density_formula _ h]; simp
    · rw [density_support _ h,density_support _ h]
  · rfl

def invertRail (x : Rail n) : Rail n := fun t=>invertCube (x t)

theorem invertRail_meas (n : ℕ) : Measurable (invertRail (n:=n)) :=
  Measurable.of_eval fun t=>
    (measurable_of_finite (invertCube (n:=n))).comp (measurable_pi_apply t)

theorem rail_record_invert (β : ℝ) (x : Cube n) (k : ℕ) (w : Tape n k) :
    rail β (record (invertCube x) k w) = invertRail (rail β (record x k w)) := by
  funext t
  exact pathAt_invert _ _ _ _

private theorem invert_site_batch (β Γ : ℝ) (x : Cube 1) (k : ℕ) :
    (((batch 0 Γ β x k).map (rail β)).map invertRail) =
      (batch 0 Γ β (invertCube x) k).map (rail β) := by
  rw [batch,batch,Measure.map_map (rail_m β) (measurable_record x k),
    Measure.map_map (rail_m β) (measurable_record (invertCube x) k),
    Measure.map_map (invertRail_meas 1) ((rail_m β).comp (measurable_record x k)),
    closed_weight_invert]
  congr 1
  funext w
  exact (rail_record_invert β x k w).symm

theorem invert_freeSite (Γ β : ℝ) : (freeSite Γ β).map invertRail = freeSite Γ β := by
  unfold freeSite freeLoops gibbsLoops loopMass fromStart
  simp only [Measure.map_smul _ (rail_m β).aemeasurable,
    Measure.map_smul _ (invertRail_meas 1).aemeasurable]
  congr 1
  rw [Measure.map_sum (rail_m β).aemeasurable,Measure.map_sum (invertRail_meas 1).aemeasurable]
  rw [← Measure.sum_comp_equiv (invertCubeEquiv 1)]
  congr 1
  funext x
  simp only [Function.comp_apply,invertCubeEquiv]
  rw [Measure.map_sum (rail_m β).aemeasurable,Measure.map_sum (invertRail_meas 1).aemeasurable]
  rw [Measure.map_sum (rail_m β).aemeasurable]
  congr 1
  funext k
  have h := invert_site_batch β Γ (invertCube x) k
  rw [show invertCube (invertCube x) = x from (invertCubeEquiv 1).left_inv x] at h
  exact h

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.invert_freeSite
