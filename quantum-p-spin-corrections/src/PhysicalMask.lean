module

public import PhysicalFullProfile
public import ColdFeature
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
namespace Paper3.PhysicalGlue
open Paper3.Labels
variable {n : ℕ}
def activeCount (k : Profile n) := #{i | 0 < k i}
def openFeatureMean (p : ℕ) (L : ℝ) (k : Profile n) (x : Spin n) (u : OpenSlots k → ℝ) :
    EuclideanSpace ℝ (Word n p) :=
  L⁻¹ • ∫ t in Set.Icc (0:ℝ) L,
    FrozenUpper.physical_feature p (atTime (fun j : OpenSlots k => j.1) x u t)

theorem openFeatureMean_meas (p : ℕ) (L : ℝ) (k : Profile n) (x : Spin n) :
    Measurable (openFeatureMean p L k x) := by
  have hm : Measurable (fun z : (OpenSlots k → ℝ) × ℝ =>
      FrozenUpper.physical_feature p (atTime (fun j : OpenSlots k => j.1) x z.1 z.2)) :=
    (measurable_of_countable (FrozenUpper.physical_feature (n:=n) p)).comp (at_meas (fun j : OpenSlots k => j.1) x)
  unfold openFeatureMean
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Set.Icc (0:ℝ) L))).measurable.const_smul (L⁻¹)

/-- Literal block event of FiniteOrder 697–705: the allowed fraction of touched sites and
    the same block mean must be close to both actual endpoint features. -/
def frozenBlockMask (p : ℕ) (L α η : ℝ) (k : Profile n) (x y : Spin n) :
    Set (OpenSlots k → ℝ) :=
  {u | (activeCount k:ℝ) ≤ (n:ℝ)*α ∧
    ‖openFeatureMean p L k x u - FrozenUpper.physical_feature p x‖ ≤ η ∧
    ‖openFeatureMean p L k x u - FrozenUpper.physical_feature p y‖ ≤ η}

theorem frozenBlockMask_meas (p : ℕ) (L α η : ℝ) (k : Profile n) (x y : Spin n) :
    MeasurableSet (frozenBlockMask p L α η k x y) := by
  unfold frozenBlockMask
  change MeasurableSet (({_u | (activeCount k:ℝ) ≤ (n:ℝ)*α} : Set (OpenSlots k → ℝ)) ∩
    ({u | ‖openFeatureMean p L k x u - FrozenUpper.physical_feature p x‖ ≤ η} ∩
    {u | ‖openFeatureMean p L k x u - FrozenUpper.physical_feature p y‖ ≤ η}))
  exact (measurableSet_le measurable_const measurable_const).inter
     ((measurableSet_le ((openFeatureMean_meas p L k x).sub_const _).norm measurable_const).inter
       (measurableSet_le ((openFeatureMean_meas p L k x).sub_const _).norm measurable_const))

theorem active_join_bound (k l : Profile n) : activeCount (k+l) ≤ activeCount k + activeCount l := by
  unfold activeCount
  have h : (univ.filter fun i : Fin n => 0 < (k+l) i) =
      (univ.filter fun i : Fin n => 0 < k i) ∪ (univ.filter fun i : Fin n => 0 < l i) := by
    ext i
    simp
  rw [h]
  exact card_union_le _ _

#print axioms openFeatureMean_meas
#print axioms frozenBlockMask_meas
#print axioms active_join_bound
end Paper3.PhysicalGlue

