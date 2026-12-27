import ADMaximal

/-! One exceptional set controls every interval starting at the origin. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift

variable {X : Type} {S : X → X} {F : Set X} {a b : ℝ}

def exceptional (S : X → X) (F : Set X) (a : ℝ) := ⋃ n, excess S F a n

theorem exceptional_small [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hS : MeasurePreserving S μ μ) (hF : MeasurableSet F) (ha : 0 < a)
    (hb : μ.real F < b*a) : μ (exceptional S F a) ≤ ENNReal.ofReal b := by
  rw [exceptional,(excess_mono S F a).measure_iUnion]
  refine iSup_le fun n => ?_
  have hv := lt_of_le_of_lt (finite_max a hS hF n) hb
  have h := ENNReal.ofReal_le_ofReal (lt_of_mul_lt_mul_right hv ha.le).le
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h

theorem sum_le_peak (S : X → X) (F : Set X) (a : ℝ) (x : X) (n : ℕ) :
    (∑ i ∈ Finset.range n, F.indicator (fun _ => (1:ℝ)) (S^[i] x)) ≤
      peak S F a n x + n*a := by
  induction n generalizing x with
  | zero => simp [peak]
  | succ n ih =>
    rw [Finset.sum_range_succ',Nat.cast_succ,peak]
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
    have h := ih (S x)
    linarith [le_max_right (0:ℝ) (F.indicator (fun _ => (1:ℝ)) x - a + peak S F a n (S x))]

theorem prefix_budget {x : X} (good : x ∉ exceptional S F a) (n : ℕ) :
    ∑ i ∈ Finset.range n, F.indicator (fun _ => (1:ℝ)) (S^[i] x) ≤ n*a := by
  have hh : ¬ 0 < peak S F a n x := fun h => good (mem_iUnion.mpr ⟨n,h⟩)
  exact (sum_le_peak S F a x n).trans (add_le_of_nonpos_left (not_lt.mp hh))

def step {A : Type} (x : Tape A) (i : ℤ) := x (i+1)
def back {A : Type} (x : Tape A) (i : ℤ) := x (i-1)

theorem step_back {A : Type} (x : Tape A) : step (back x) = x := by
  funext i
  simp [step,back]

theorem back_step {A : Type} (x : Tape A) : back (step x) = x := by
  funext i
  simp [step,back]

theorem back_preserves {A : Type} [MeasurableSpace A] {μ : Measure (Tape A)}
    (hs : MeasurePreserving step μ μ) : MeasurePreserving back μ μ := by
  have hb : Measurable (back (A:=A)) := Measurable.of_eval fun i => measurable_pi_apply (i-1)
  refine ⟨hb,?_⟩
  calc
    μ.map back = (μ.map step).map back := congrArg (Measure.map back) hs.map_eq.symm
    _ = μ.map (back ∘ step) := Measure.map_map hb hs.measurable
    _ = μ := by rw [show (back (A:=A)) ∘ step = id from funext back_step,Measure.map_id]

end ToralAbC.Nested.Descent.Shift
