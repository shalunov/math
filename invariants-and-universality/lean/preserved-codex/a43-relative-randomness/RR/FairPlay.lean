import RR.Almost
import RR.Branch
open MeasureTheory Set RR.Transport RR.Fourier RR.Prune RR.Trials
open scoped Classical ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
namespace RR.Lottery
noncomputable section
variable {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem draw_mass (a : Code I) (U : I → Set Tape) (h : ∀ i, MeasurableSet (U i)) :
    MeasurableSet {x | next x (draw a x) ∈ U (draw a x)} ∧
    fairHaar.real {x | next x (draw a x) ∈ U (draw a x)} =
      (∑ i, fairHaar.real (U i)) / Fintype.card I := by
  let μ := Measure.pi (fun _ : I => fairHaar)
  let : IsProbabilityMeasure (uniform I) :=
    ⟨by rw [← (choice a).map_eq,Measure.map_apply (choice a).measurable MeasurableSet.univ,
      preimage_univ,measure_univ]⟩
  have sw : MeasurePreserving Prod.swap (μ.prod (uniform I)) ((uniform I).prod μ) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have k := sw.comp (split (I:=I) a)
  let E := {p : I × (I → Tape) | p.2 p.1 ∈ U p.1}
  have q : MeasurableSet E := by
    have e : E = ⋃ i, {z : I × (I → Tape) | z.1 = i} ∩ {z | z.2 i ∈ U i} := by
      ext z
      simp [E]
    rw [e]
    exact MeasurableSet.iUnion fun i =>
      ((measurableSet_singleton i).preimage measurable_fst).inter
        ((h i).preimage ((measurable_pi_apply i).comp measurable_snd))
  refine ⟨q.preimage k.measurable,(k.measureReal_preimage q.nullMeasurableSet).trans ?_⟩
  rw [measure_slice _ _ q,uniform,integral_smul_measure,integral_count,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,inv_mul_eq_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have b : MeasurePreserving (Function.eval i) μ fairHaar := measurePreserving_eval _ i
  exact b.measureReal_preimage (h i).nullMeasurableSet
end
end RR.Lottery

namespace RR.Process
noncomputable section
open RR.Lottery
variable {I : Type} [Fintype I] {m : ℕ} [NeZero m] (P : Process I m)
def replay (b : Code (Fin m)) (Y : Record) : ℕ → List I → Tape → Record
  | 0, g, _ => {k | Nat.pair (Words.code g) k ∈ Y}
  | n+1, g, x => outcome P.F m (draw b x).val (fun i => replay b Y n (i::g) (next x i))

theorem replay_law (b : Code (Fin m)) (Y : Record) (n : ℕ) (g : List I) :
    MeasurePreserving (P.replay b Y n g) fairHaar (P.sim Y n g) := by
  induction n generalizing g with
  | zero =>
    refine ⟨measurable_const,?_⟩
    simp [sim,replay,trial]
  | succ n ih =>
    let μ := Measure.pi (fun i => P.sim Y n (i::g))
    have t : MeasurePreserving (fun x => (Lottery.next x (I:=I),draw b x)) fairHaar
        ((Measure.pi (fun _ : I => fairHaar)).prod (coin m)) := by
      rw [← coin_eq]; exact Lottery.split b
    have r : MeasurePreserving (fun x : I → Tape => fun i => P.replay b Y n (i::g) (x i))
        (Measure.pi (fun _ : I => fairHaar)) μ := by
      refine ⟨Measurable.of_eval fun i => (ih (i::g)).measurable.comp (measurable_pi_apply i),?_⟩
      rw [Measure.pi_map_pi (fun i => (ih (i::g)).measurable.aemeasurable)]
      simp_rw [fun i => (ih (i::g)).map_eq]
      rfl
    have j : MeasurePreserving (play P.F) (μ.prod (coin m)) (P.sim Y (n+1) g) := by
      have k := inputs (Y:=fun i => P.trial Y n (i::g)) (fun i => P.trial_meas _ _ _)
      refine ⟨play_meas P.op,?_⟩
      change (Measure.prod (Measure.pi (fun i => (draws I m).map (P.trial Y n (i::g))))
        (coin m)).map (play P.F) = _
      rw [← k.map_eq,Measure.map_map (play_meas P.op) k.measurable]
      rfl
    exact j.comp ((r.prod (MeasurePreserving.id _)).comp t)

variable [MeasurableSpace I] [MeasurableSingletonClass I]
def playEvent (a : Code I) (b : Code (Fin m)) (Y : Record) (v : Tape) (j n : ℕ) :
    ℕ → List I → Set Tape
  | 0, g => {x | walk P.T g v ∈ block j ∧ out j ∈ P.replay b Y n g x}
  | k+1, g => {x | Lottery.next x (draw a x) ∈ playEvent a b Y v j n k (draw a x :: g)}

theorem play_mass (a : Code I) (b : Code (Fin m)) (Y : Record) (v : Tape) (j n k : ℕ)
    (g : List I) :
    MeasurableSet (P.playEvent a b Y v j n k g) ∧
    fairHaar.real (P.playEvent a b Y v j n k g) =
      iterate (fun i w => i::w)
        (fun w => (block j).indicator (fun _ => (P.sim Y n w).real (question (out j)))
          (walk P.T w v)) k g := by
  induction k generalizing g with
  | zero =>
    rw [playEvent,iterate]
    by_cases h : walk P.T g v ∈ block j
    · rw [Set.indicator_of_mem h]
      simp only [h,true_and]
      have u := (open_question (out j)).meas
      have r := P.replay_law b Y n g
      have t := r.measureReal_preimage u.nullMeasurableSet
      exact ⟨u.preimage r.measurable,t⟩
    rw [Set.indicator_of_notMem h]
    simp [h]
  | succ k ih =>
    have e := draw_mass a (fun i => P.playEvent a b Y v j n k (i::g)) (fun i => (ih _).1)
    refine ⟨e.1,e.2.trans ?_⟩
    rw [iterate,avg]
    exact congrArg (fun z : ℝ => z / Fintype.card I) (Finset.sum_congr rfl fun i _ => (ih _).2)
end
end RR.Process
