import IU13BRead
import IU13BStem
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
§13.B.1. The Borel test for membership in the generic on enumerated conditions.
A false flag marks an unused slot. Enumerations may repeat entries. Only the
first specified number of terms of the padded stem are tested. Validity and
finiteness of the commitments are properties of the conditions being encoded.
-/

set_option autoImplicit false
noncomputable section
namespace IU13B

abbrev Code := (ℕ → Bool × C × C) × (ℕ × Stream) × (ℕ → Bool × C)

theorem enumerate_countable {α : Type*} [Inhabited α] (S : Set α) (hS : S.Countable) :
    ∃ e : ℕ → Bool × α, ∀ x, x ∈ S ↔ ∃ i, (e i).1 = true ∧ (e i).2 = x := by
  by_cases hs : S.Nonempty
  · obtain ⟨f, hf⟩ := hS.exists_eq_range hs
    refine ⟨fun n => (true, f n), fun x => ?_⟩
    rw [hf]
    exact ⟨fun ⟨i, e⟩ => ⟨i, rfl, e⟩, fun ⟨i, _, e⟩ => ⟨i, e⟩⟩
  · refine ⟨fun _ => (false, default), fun x => ?_⟩
    simp [Set.not_nonempty_iff_eq_empty.mp hs]

theorem enumerate_assignment (a : Assignment) :
    ∃ e : ℕ → Bool × C × C, ∀ x y, a.val x = some y ↔
      ∃ i, (e i).1 = true ∧ (e i).2 = (x, y) := by
  let S := {z : C × C | a.val z.1 = some z.2}
  have hS : S.Countable := by
    refine (a.small.image (fun x => (x, (a.val x).getD default))).mono ?_
    rintro ⟨x, y⟩ (he : a.val x = some y)
    exact ⟨x, by change a.val x ≠ none; simp [he], by simp [he]⟩
  obtain ⟨e, he⟩ := enumerate_countable S hS
  exact ⟨e, fun x y => he (x, y)⟩

def Reads (p : Code) (r : Stream) : Prop :=
  (∀ n < p.2.1.1, p.2.1.2 n = r n) ∧
  (∀ i, (p.1 i).1 = true → g r (p.1 i).2.1 = (p.1 i).2.2) ∧
  (∀ i, (p.2.2 i).1 = true → ∀ n ≥ p.2.1.1, ∀ k < n,
    bits (r n (p.2.2 i).2) k = g r (p.2.2 i).2 k)

theorem Reads_measurable : MeasurableSet {z : Code × Stream | Reads z.1 z.2} := by
  have hp : Measurable (fun z : Code × Stream => z.1) := measurable_fst
  have hr : Measurable (fun z : Code × Stream => z.2) := measurable_snd
  have hlen := hp.snd.fst.fst
  apply measurableSet_setOfPred.mpr
  unfold Reads
  refine Measurable.and (Measurable.forall fun n => ?_) (Measurable.and
    (Measurable.forall fun i => ?_) (Measurable.forall fun i => ?_))
  · exact Measurable.imp (measurable_const.lt hlen)
      (((measurable_pi_apply n).comp hp.snd.fst.snd).eq ((measurable_pi_apply n).comp hr))
  · have he := (measurable_pi_apply i).comp hp.fst
    exact Measurable.imp (he.fst.eq_const true)
      ((g_measurable.comp (hr.prodMk he.snd.fst)).eq he.snd.snd)
  · have he := (measurable_pi_apply i).comp hp.snd.snd
    have hx := hr.prodMk he.snd
    refine Measurable.imp (he.fst.eq_const true) (Measurable.forall fun n =>
      Measurable.imp (hlen.le' measurable_const) (Measurable.forall fun k =>
        Measurable.imp measurable_const ?_))
    exact ((measurable_of_countable (fun v : Fin (2^n) => bits v k)).comp
      ((eval_continuous n).measurable.comp hx)).eq
        ((measurable_pi_apply k).comp (g_measurable.comp hx))

instance stream_standardBorel : StandardBorelSpace Stream := inferInstance
instance code_standardBorel : StandardBorelSpace Code := inferInstance

private theorem cantor_not_countable : ¬ Countable C := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat C
  obtain ⟨n, hn⟩ := hf (fun i => !(f i i))
  have he : f n n = !(f n n) := congrFun hn n
  cases hbit : f n n <;> simp [hbit] at he

theorem code_not_countable : ¬ Countable Code := by
  intro h
  have hinj : Function.Injective (fun x : C =>
      ((default, default, fun _ => (true, x)) : Code)) := by
    intro x y he
    exact congrArg (fun z : Code => (z.2.2 0).2) he
  exact cantor_not_countable hinj.countable

theorem stream_not_countable : ¬ Countable Stream := by
  intro h
  have hs : Function.Surjective (fun r : Stream => fun n => bits (r (n+1) default) 0) := by
    intro x
    refine ⟨(fun n => match n with
      | 0 => default
      | n+1 => ContinuousMap.const C
        (if x n then ⟨1, Nat.one_lt_two_pow (Nat.succ_ne_zero n)⟩ else 0)), ?_⟩
    funext n
    change bits (if x n then (⟨1, Nat.one_lt_two_pow (Nat.succ_ne_zero n)⟩ :
      Fin (2^(n+1))) else 0) 0 = x n
    cases x n <;> simp [bits, Nat.testBit_zero]
  exact cantor_not_countable hs.countable

def codeEquiv : Code ≃ᵐ C :=
  PolishSpace.measurableEquivNatBoolOfNotCountable code_not_countable

def streamEquiv : Stream ≃ᵐ C :=
  PolishSpace.measurableEquivNatBoolOfNotCountable stream_not_countable

/-- A single real parameter for the entire stream. -/
theorem real_g_measurable :
    Measurable ((fun p : Stream × C => g p.1 p.2) ∘
      ⇑(streamEquiv.symm.prodCongr (MeasurableEquiv.refl C))) :=
  g_measurable.comp (streamEquiv.symm.prodCongr (MeasurableEquiv.refl C)).measurable

theorem real_Reads_measurable :
    MeasurableSet {z : C × C | Reads (codeEquiv.symm z.1) (streamEquiv.symm z.2)} :=
  Reads_measurable.preimage (codeEquiv.symm.prodCongr streamEquiv.symm).measurable

end IU13B
