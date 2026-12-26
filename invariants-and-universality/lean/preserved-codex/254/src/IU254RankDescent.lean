import IU254WitnessClosure
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Set Order MeasureTheory

namespace InvariantsUniversality.LeastSupports.IdealField

variable {Z : Type*} [TopologicalSpace Z]

/-- The simultaneous recursion of the sets B at all finite witness
prefixes. At limits take the intersection for each prefix separately. -/
noncomputable def stage (W : Set (Z × Witness)) (a : Ordinal.{0}) : Word → Set Z :=
  Ordinal.limitRecOn (motive := fun _ => Word → Set Z) a (B0 W)
    (fun _ S p => B0 W p ∩ ⋃ i, S (child p i))
    (fun b _ S p => ⋂ c : Iio b, S c.val c.property p)

theorem stage_zero (W : Set (Z × Witness)) (p : Word) : stage W 0 p = B0 W p := by
  unfold stage
  rw [Ordinal.limitRecOn_zero]

theorem stage_succ (W : Set (Z × Witness)) (a : Ordinal.{0}) (p : Word) :
    stage W (succ a) p = B0 W p ∩ ⋃ i, stage W a (child p i) := by
  unfold stage
  rw [succ_eq_add_one,Ordinal.limitRecOn_add_one]

theorem stage_limit (W : Set (Z × Witness)) {a : Ordinal.{0}} (ha : IsSuccLimit a)
    (p : Word) : stage W a p = ⋂ c : Iio a, stage W c.val p := by
  unfold stage
  rw [Ordinal.limitRecOn_limit _ _ _ _ ha]

/-- At a limit the child sets lie inside the corresponding child
sets at each earlier rank. Apply the earlier successor inclusions
before intersecting over those ranks. -/
theorem stage_succ_subset (W : Set (Z × Witness)) (a : Ordinal.{0}) (p : Word) :
    stage W (succ a) p ⊆ stage W a p := by
  induction a using Ordinal.limitRecOn generalizing p with
  | zero =>
    rw [stage_succ,stage_zero W p]
    exact inter_subset_left
  | add_one a ih =>
    rw [← succ_eq_add_one,stage_succ W (succ a) p,stage_succ W a p]
    exact inter_subset_inter_right _ (iUnion_mono fun i => ih (child p i))
  | limit a ha ih =>
    rw [stage_succ W a p,stage_limit W ha p]
    refine subset_iInter fun c => Set.Subset.trans ?_ (ih c.val c.property p)
    rw [stage_succ W c.val p]
    refine inter_subset_inter_right _ (iUnion_mono fun i => ?_)
    rw [stage_limit W ha (child p i)]
    exact iInter_subset _ c

theorem stage_anti (W : Set (Z × Witness)) (p : Word) :
    Antitone (fun a => stage W a p) := by
  intro b a h
  change stage W a p ⊆ stage W b p
  induction a using Ordinal.limitRecOn with
  | zero =>
    obtain rfl := nonpos_iff_eq_zero.mp h
    exact subset_rfl
  | add_one a ih =>
    rcases h.eq_or_lt with he | hl
    · exact he ▸ subset_rfl
    · exact (stage_succ_subset W a p).trans (ih (lt_add_one_iff.mp hl))
  | limit a ha _ =>
    rcases h.eq_or_lt with he | hl
    · exact he ▸ subset_rfl
    · rw [stage_limit W ha p]
      exact iInter_subset _ (⟨b,hl⟩ : Iio a)

/-- A genuine witness survives every step, choosing its next digit
at successor stages. -/
theorem projectionAt_subset_stage (W : Set (Z × Witness)) (a : Ordinal.{0}) (p : Word) :
    projectionAt W p ⊆ stage W a p := by
  induction a using Ordinal.limitRecOn generalizing p with
  | zero =>
    rw [stage_zero]
    exact subset_closure
  | add_one a ih =>
    rw [← succ_eq_add_one,stage_succ]
    intro z hz
    refine ⟨subset_closure hz,?_⟩
    obtain ⟨w,he,hw⟩ := hz
    exact mem_iUnion.2 ⟨w p.1,ih (child p (w p.1)) ⟨w,extends_child he,hw⟩⟩
  | limit a ha ih =>
    rw [stage_limit W ha]
    exact subset_iInter fun c => ih c.val c.property p

/-- Only countably many intersections are needed below a countable
ordinal, so each approximating set at such a stage is Borel. -/
theorem measurableSet_stage [MeasurableSpace Z] [BorelSpace Z]
    (W : Set (Z × Witness)) (a : Ordinal.{0}) (ha : (Iio a).Countable) (p : Word) :
    MeasurableSet (stage W a p) := by
  induction a using Ordinal.limitRecOn generalizing p with
  | zero =>
    rw [stage_zero]
    exact isClosed_closure.measurableSet
  | add_one a ih =>
    rw [← succ_eq_add_one,stage_succ]
    have hc : (Iio a).Countable := ha.mono (Iio_subset_Iio (le_succ a))
    exact isClosed_closure.measurableSet.inter
      (MeasurableSet.iUnion fun i => ih hc (child p i))
  | limit a hlim ih =>
    rw [stage_limit W hlim]
    let _ : Countable (Iio a) := Set.countable_coe_iff.2 ha
    exact MeasurableSet.iInter fun c =>
      ih c.val c.property (ha.mono (Iio_subset_Iio (le_of_lt c.property))) p

#print axioms stage_zero
#print axioms stage_succ
#print axioms stage_limit
#print axioms stage_succ_subset
#print axioms stage_anti
#print axioms projectionAt_subset_stage
#print axioms measurableSet_stage

end InvariantsUniversality.LeastSupports.IdealField
