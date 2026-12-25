import GH.Base
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace GH
universe u
variable {X : Type u} [MeasurableSpace X]
def Quant (G : SimpleGraph X) : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y] (v : Y → X) (_ : Measurable v)
    (P : Y → X → Prop) (_ : MeasurableSet {p : Y × X | P p.1 p.2}),
    MeasurableSet {y | ∃ w, G.Reachable (v y) w ∧ P y w}

variable {G : SimpleGraph X}
theorem Quant.ex (q : Quant G) {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
    {v : Y → X} (hv : Measurable v) {P : Y → X → Prop}
    (hr : ∀ y w, P y w → G.Reachable (v y) w)
    (hp : MeasurableSet {p : Y × X | P p.1 p.2}) : MeasurableSet {y | ∃ w, P y w} := by
  convert q v hv P hp using 1
  exact Set.ext fun y => ⟨fun ⟨w,h⟩ => ⟨w,hr y w h,h⟩, fun ⟨w,_,h⟩ => ⟨w,h⟩⟩

theorem meas_near [StandardBorelSpace X] (q : Quant G) (adj : MeasurableSet {p : X × X | G.Adj p.1 p.2})
    (n : ℕ) : MeasurableSet {p : X × X | Near G n p.1 p.2} := by
  induction n with
  | zero => simpa [Near] using (measurableSet_eq_fun (measurable_fst (α := X) (β := X)) measurable_snd)
  | succ n ih =>
    simp only [near_succ, Set.ofPred_or]
    refine (measurableSet_eq_fun measurable_fst measurable_snd).union
      (q.ex measurable_fst (fun _ _ h => h.1.reachable) ?_)
    exact (adj.preimage (measurable_fst.fst.prodMk measurable_snd)).inter
      (ih.preimage (measurable_snd.prodMk measurable_fst.snd))
end GH
