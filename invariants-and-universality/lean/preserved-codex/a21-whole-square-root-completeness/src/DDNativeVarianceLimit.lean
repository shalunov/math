import DDNativeRowMeasure
import Mathlib.Tactic.NormNum

noncomputable section
open Function Filter Topology Set MeasureTheory
open scoped ENNReal symmDiff
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration Native
open scoped Classical

def pairStep (x : TapePair Letter) : TapePair Letter := (step x.1,step x.2)

theorem pairStep_iterate_eval (J : Nat) (x : TapePair Letter) :
    (pairStep^[J]) x = ((step^[J]) x.1,(step^[J]) x.2) := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [pairStep,Function.iterate_succ_apply']

theorem pairStep_continuous : Continuous pairStep :=
  (step_continuous.comp continuous_fst).prodMk (step_continuous.comp continuous_snd)

theorem iterates_stage (T : Trees) (e : Tolerances) (k : Nat) (j : Row T k)
    (i : Fin (angleAt T e k).q) (J : Nat) :
    (step^[J]) (stageTape T e k j i) =
      fun t => cyclicRaw (twisted T e k j) ((i.val+J:Nat)+t) := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply',ih]
    funext t
    change cyclicRaw _ ((i.val+J:Nat)+(t+1)) = _
    congr 1
    simp only [Int.natCast_add,Int.natCast_one]
    omega

theorem score_shift_disagreement (S : Set (TapePair Letter)) (x : TapePair Letter) (J : Nat) :
    eventScore (S ∆ ((pairStep^[J]) ⁻¹' S)) x =
      (eventScore S x - eventScore S ((pairStep^[J]) x))^2 := by
  by_cases hx : x ∈ S <;> by_cases ht : (pairStep^[J]) x ∈ S <;>
    norm_num [eventScore,Set.symmDiff_def,hx,ht]

variable (T : Trees) (e : Tolerances)
variable [MeasurableSpace Letter] [BorelSpace Letter]

theorem measured_deep_variance (j : ∀ n, Row T n) (n d : Nat)
    (S : Set (TapePair Letter)) (K : Nat) (hK : K ≤ widthAt T e n)
    (hlocal : ∀ x y : TapePair Letter, equalOnRadius K x y → (x ∈ S ↔ y ∈ S)) :
    let k := n+1+d
    let J := countCols T e n * DualGauge.copies T e n * widthAt T e n
    let p := mean (lowScore T e (n:=n) S)
    2*p*(1-p) ≤ 64 * ((levels T e j k).prod (levels T e j k) : Measure (TapePair Letter)).real
      (S ∆ ((pairStep^[J]) ⁻¹' S)) := by
  intro k J p
  rw [original_product_eval]
  have h := deep_two_row_variance T e d (j k) (j k) S K hK hlocal
  convert h using 2
  apply congrArg mean
  funext z
  rw [score_shift_disagreement,pairStep_iterate_eval,iterates_stage,iterates_stage]
  rfl

theorem limiting_deep_variance (j : ∀ n, Row T n) {μ : ProbabilityMeasure (Int → Letter)}
    {φ : Nat → Nat} (hφ : StrictMono φ) (hμ : Tendsto (levels T e j ∘ φ) atTop (𝓝 μ))
    (n : Nat) {S : Set (TapePair Letter)} (hS : IsClopen S)
    (K : Nat) (hK : K ≤ widthAt T e n)
    (hlocal : ∀ x y : TapePair Letter, equalOnRadius K x y → (x ∈ S ↔ y ∈ S)) :
    let J := countCols T e n * DualGauge.copies T e n * widthAt T e n
    let p := mean (lowScore T e (n:=n) S)
    2*p*(1-p) ≤ 64 * (μ.prod μ : Measure (TapePair Letter)).real (S ∆ ((pairStep^[J]) ⁻¹' S)) := by
  intro J p
  let D := S ∆ ((pairStep^[J]) ⁻¹' S)
  have hpre := hS.preimage (pairStep_continuous.iterate J)
  have hD : IsClopen D := by
    change IsClopen (S ∆ ((pairStep^[J]) ⁻¹' S))
    rw [Set.symmDiff_def]
    exact (hS.diff hpre).union (hpre.diff hS)
  have hL : Tendsto (fun k => (levels T e j (φ k)).prod (levels T e j (φ k))) atTop (𝓝 (μ.prod μ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (μ,μ)).comp (hμ.prodMk_nhds hμ)
  have ht := probabilityReal_limit_clopen hL hD
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.mul ht)
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (n+1))] with k hk
  have hd : n+1+(φ k-(n+1)) = φ k := by omega
  have H := measured_deep_variance T e j n (φ k-(n+1)) S K hK hlocal
  simpa only [hd] using H

#print axioms measured_deep_variance
#print axioms limiting_deep_variance
end ToralAbC.Nested.Descent.Shift.Paired
