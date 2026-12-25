import BTStage

/-! The stage tests are countably many Borel equalities and implications. -/
namespace Blocks.Stage
open InvariantsUniversality.Deletion.SupportPacking
variable {k D : Type} [Field k] [AddCommGroup D] [Module k D] {m n : ℕ}
    {X : Type} [MeasurableSpace X]

theorem test_all {I : Type} [Countable I] {p : X → I → Prop}
    (h : ∀ i, MeasurableSet {x | p x i}) : MeasurableSet {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

theorem test_imp {p q : X → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x → q x} := by
  simp only [imp_iff_not_or]
  exact hp.compl.union hq

theorem test_saturated (s : Set (Fin m)) :
    MeasurableSet {v : Fin m → ℝ | Saturated v s} := by
  unfold Saturated
  apply test_all
  intro i
  apply test_all
  intro j
  apply test_imp (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j))
  by_cases h : i ∈ s → j ∈ s <;> simp [h]

variable (F : Stage k m)

def basic (x : Fin (n+1) → Fin m) (r : Fin (n+1)) (w : Fin (n+1) → ℕ) : F.E.V :=
  word F.E.op r.val fun i => F.g (x (liftSlot r i), w (liftSlot r i))

def Reads (H : (Fin (n+1) → ℝ) → Sheet.Values n ℕ D) (v : Fin m → ℝ)
    (f p : F.E.V →ₗ[k] D) : Prop :=
  ∀ x r w, (f (F.basic x r w), p (F.basic x r w)) = H (v ∘ x) r w

variable [MeasurableSpace D] [StandardBorelSpace D]

omit [AddCommGroup D] [StandardBorelSpace D] in
theorem eval_measurable {H : (Fin (n+1) → ℝ) → Sheet.Values n ℕ D}
    (hH : Measurable H) (x : Fin (n+1) → Fin m) (r : Fin (n+1))
    (w : Fin (n+1) → ℕ) : Measurable (fun v : Fin m → ℝ => H (v ∘ x) r w) := by
  have h : Measurable (fun v : Fin m → ℝ => v ∘ x) :=
    Measurable.of_eval (fun i => measurable_pi_apply (x i))
  exact (measurable_pi_apply w).comp ((measurable_pi_apply r).comp (hH.comp h))

variable [Countable F.E.V] (f p : (Fin m → ℝ) → F.E.V →ₗ[k] D)
    (hf : ∀ x, Measurable fun v => f v x) (hp : ∀ x, Measurable fun v => p v x)
include hf hp

omit [Countable F.E.V] in
theorem test_reads {H : (Fin (n+1) → ℝ) → Sheet.Values n ℕ D} (hH : Measurable H) :
    MeasurableSet {v | F.Reads H v (f v) (p v)} := by
  unfold Reads
  apply test_all
  intro x
  apply test_all
  intro r
  apply test_all
  intro w
  exact measurableSet_eq_fun ((hf _).prodMk (hp _)) (eval_measurable hH x r w)

theorem test_fits (n : ℕ) : MeasurableSet {v | F.Fits n v (f v) (p v)} := by
  have zf (x) : MeasurableSet {v | f v x = 0} := hf x (measurableSet_singleton 0)
  have zp (x) : MeasurableSet {v | p v x = 0} := hp x (measurableSet_singleton 0)
  unfold Fits
  simp only [Set.ofPred_and]
  refine MeasurableSet.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))
  · exact test_all fun x => test_imp (zf x) (zp x)
  · apply test_all
    intro x
    apply test_imp (zp x)
    apply test_all
    intro y
    exact (zf _).inter (zf _)
  · exact test_all fun _ => zp _
  · apply test_all
    intro s
    apply test_imp (test_saturated s)
    exact test_all fun x => test_imp (zp x) (zp _)
  · apply test_all
    intro i
    apply test_all
    intro j
    apply test_all
    intro l
    exact test_imp (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j))
      (measurableSet_eq_fun (hf _) (hf _))

end Blocks.Stage
