import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.NormNum

/-! Literal historical §8.3.1 definitions and budget bodies, not
new proof work. Donor §855 same book source, Git blob
486b7300cb54306d2348e71d16f06974ff18e928, lines 9355–9357,
9370–9377 and 14984–15061. Only the enclosing open/namespace and
the variables needed by the first two declarations are restored. -/
open Set Filter MeasureTheory
open scoped Classical ENNReal BigOperators

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

section HistoricalOccupancy
variable {X : Type*} [MeasurableSpace X]
variable {S : Type*} [Fintype S]

noncomputable def childOccupancy (child : S→X→X) (A : Set X) (x : X) : ℕ :=
  (Finset.univ.filter (fun s=>child s x∈A)).card

theorem measurable_childOccupancy (child : S→X→X) (hC : ∀ s,Measurable (child s))
    (A : Set X) (hA : MeasurableSet A) : Measurable (childOccupancy child A) := by
  have he : childOccupancy child A = fun x=>∑ s:S,if child s x∈A then 1 else 0 := by
    funext x
    simp [childOccupancy]
  rw [he]
  exact Finset.measurable_fun_sum _ (fun s _=>
    Measurable.ite (hC s hA) measurable_const measurable_const)
end HistoricalOccupancy

noncomputable def rosterHeavy {W : Type*} (child : Fin 64→W→W) (A : Set W) : Set W :=
  {w | 32≤childOccupancy child A w}

noncomputable def rosterDecoderFailure {W C : Type*} (advance : C→C)
    (child : Fin 64→W→W) (parentBad : C→Set W) : ℕ→C→Set W
  | 0,c => parentBad c
  | n+1,c => parentBad c ∪ rosterHeavy child (rosterDecoderFailure advance child parentBad n (advance c))

theorem rosterHeavy_mono {W : Type*} (child : Fin 64→W→W) :
    Monotone (rosterHeavy child) := by
  intro A B h w hw
  change 32≤childOccupancy child A w at hw
  change 32≤childOccupancy child B w
  apply hw.trans
  unfold childOccupancy
  apply Finset.card_le_card
  intro s hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h (Finset.mem_filter.mp hs).2⟩

theorem rosterDecoderFailure_mono {W C : Type*} (advance : C→C)
    (child : Fin 64→W→W) (parentBad : C→Set W) (c : C) :
    Monotone (fun n=>rosterDecoderFailure advance child parentBad n c) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing c with
  | zero => exact subset_union_left
  | succ n ih =>
    exact union_subset_union subset_rfl (rosterHeavy_mono child (ih (advance c)))

theorem rosterDecoderFailure_measurable {W C : Type*} [MeasurableSpace W]
    (advance : C→C) (child : Fin 64→W→W) (parentBad : C→Set W)
    (hm : ∀ s,Measurable (child s)) (hP : ∀ c,MeasurableSet (parentBad c)) (n : ℕ) (c : C) :
    MeasurableSet (rosterDecoderFailure advance child parentBad n c) := by
  induction n generalizing c with
  | zero => exact hP c
  | succ n ih =>
    exact (hP c).union ((measurable_childOccupancy child hm _ (ih (advance c)))
      (measurableSet_Ici : MeasurableSet (Ici (32:ℕ))))

/-- The measured bad events are Borel envelopes: this proof never
tests failure of an unbounded program. One common event controls
every actual query at both original parents. -/
theorem rosterDecoderFailure_budget {W C : Type*} [MeasurableSpace W]
    (advance : C→C) (child : Fin 64→W→W) (parentBad : C→Set W)
    (hm : ∀ s,Measurable (child s)) (hP : ∀ c,MeasurableSet (parentBad c))
    (μ : Measure W) {δ : ℝ≥0∞} (hδ : 4*δ≤1/8)
    (hBudget : ∀ c,μ (parentBad c)≤2*δ)
    (expand : ∀ A,MeasurableSet A → μ A≤1/8 → μ (rosterHeavy child A)≤μ A/2)
    (c : C) :
    μ (⋃ n,rosterDecoderFailure advance child parentBad n c)≤4*δ := by
  have htwo : 2*δ+2*δ=4*δ := by
    calc
      2*δ+2*δ=(2+2)*δ := (add_mul _ _ _).symm
      _=4*δ := by norm_num
  have half : (4*δ)/2≤2*δ := by
    apply (ENNReal.div_le_iff (by norm_num) (by simp)).2
    calc
      4*δ=(2*2)*δ := by norm_num
      _=(2*δ)*2 := by ac_rfl
      _≤_ := le_rfl
  have hbound : ∀ n c,μ (rosterDecoderFailure advance child parentBad n c)≤4*δ := by
    intro n
    induction n with
    | zero =>
      intro c
      exact (hBudget c).trans (by rw [←htwo]; exact le_add_right le_rfl)
    | succ n ih =>
      intro c
      let A := rosterDecoderFailure advance child parentBad n (advance c)
      have hA := ih (advance c)
      have hv := expand A (rosterDecoderFailure_measurable advance child parentBad hm hP n (advance c))
        (hA.trans hδ)
      change μ (parentBad c∪rosterHeavy child A)≤4*δ
      rw [←htwo]
      refine (measure_union_le _ _).trans (add_le_add (hBudget c) (hv.trans ?_))
      exact (ENNReal.div_le_div_right hA 2).trans half
  rw [(rosterDecoderFailure_mono advance child parentBad c).measure_iUnion]
  exact iSup_le fun n=>hbound n c

end InvariantsUniversality.InvariantChoice.FiniteSlices

#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.rosterDecoderFailure_budget
