import PrefixStep
import Mathlib.Computability.TuringDegree
import Mathlib.Probability.UniformOn

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal
namespace InvariantsUniversality.LeastSupports.GoodPrefix
noncomputable section

def bits (x : Tape) : ℕ →. ℕ := fun i => Part.some (x i).toNat
def degrees : Setoid Tape := Setoid.comap bits ⟨TuringEquivalent, TuringEquivalent.equivalence⟩
def degree : Tape → Quotient degrees := Quotient.mk degrees

theorem degree_eq (x y : Tape) : degree x = degree y ↔
    Nat.RecursiveIn {bits y} (bits x) ∧ Nat.RecursiveIn {bits x} (bits y) := by
  unfold degree
  rw [Quotient.eq]
  change RecursiveIn {bits y} (bits x) ∧ RecursiveIn {bits x} (bits y) ↔ _
  rw [RecursiveIn.iff_nat, RecursiveIn.iff_nat]

def fair : Measure Tape := infinitePi fun _ : ℕ => uniformOn (univ : Set Bool)

def interleave (b r : Tape) (i : ℕ) : Bool :=
  if i % 2 = 0 then b (i / 2) else r (i / 2)

theorem interleave_measurable (b : Tape) : Measurable (interleave b) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold interleave
  split
  · exact measurable_const
  · exact measurable_pi_apply _

variable {J : Type*} {L : Set J} (e : ℕ ≃ L) (b : J → Tape)

def laws (i : ℕ) : Measure Tape := fair.map (interleave (b (e i)))

instance laws_prob (i : ℕ) : IsProbabilityMeasure (laws e b i) := by
  refine ⟨?_⟩
  rw [laws, Measure.map_apply (interleave_measurable _) MeasurableSet.univ, preimage_univ]
  unfold fair
  exact measure_univ

theorem representative_product :
    (infinitePi fun _ : ℕ => fair).map (fun r i => interleave (b (e i)) (r i)) =
      infinitePi (laws e b) := by
  let : IsProbabilityMeasure fair := by unfold fair; infer_instance
  exact infinitePi_map_pi (fun _ : ℕ => fair) (fun i => interleave_measurable (b (e i)))

def project (x : Rows) (j : L) := degree (x (e.symm j))

def Receiver (μ : ℕ → Measure Tape) [∀ i, IsProbabilityMeasure (μ i)] (K : Set Rows) :=
  Good μ K (Fin.elim0 : Fin 0 → Tape) ∧
  (∀ n, MeasurableSet {p : Fin n → Tape | Good μ K p}) ∧
  (∀ n (p : Fin n → Tape), MeasurableSet (fiber K p) ∧
    mass μ K p = (∫⁻ x, mass μ K (Fin.snoc p x) ∂μ n) ∧
    (Good μ K p → MeasurableSet {x : Tape | Good μ K (Fin.snoc p x)} ∧
      0 < μ n {x : Tape | Good μ K (Fin.snoc p x)})) ∧
  ∀ x : Rows, (∀ n, Good μ K (fun i : Fin n => x i)) → x ∈ K

theorem receive (μ : ℕ → Measure Tape) [∀ i, IsProbabilityMeasure (μ i)]
    {K : Set Rows} (hK : IsCompact K) (hp : 0 < infinitePi μ K) : Receiver μ K :=
  ⟨root_good μ hp, measurable_good μ hK,
    fun _ p => ⟨measurable_fiber hK p, tonelli μ hK p, good_next μ hK p⟩, path_mem μ hK⟩

theorem printed {A : Set (L → Quotient degrees)} {K : Set Rows}
    (sub : K ⊆ project e ⁻¹' A) (hK : IsCompact K) (hp : 0 < infinitePi (laws e b) K) :
    Receiver (laws e b) K ∧ ∀ x : Rows,
      (∀ n, Good (laws e b) K (fun i : Fin n => x i)) → project e x ∈ A :=
  ⟨receive _ hK hp, fun x hx => sub (path_mem _ hK x hx)⟩

end
end InvariantsUniversality.LeastSupports.GoodPrefix
