import Remark847Bindings
import Mathlib.Order.Setoid.Basic
import Mathlib.Topology.Clopen
import Mathlib.MeasureTheory.Measure.Dirac.Basic

open Set Function MeasureTheory
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal

namespace InvariantsUniversality.Chapter8.ClassHitTests.Remark847
noncomputable section

/-- The target of the quotient map for the universal equivalence relation on the original tapes. -/
abbrev Y := QuotientCarrier (Quotient (⊤ : Setoid Tape))
def q : Tape → Y := Quotient.mk (⊤ : Setoid Tape)
def pt : Y := q (fun _ => false)

theorem onto : Surjective q := Quotient.mk_surjective

theorem constant (t : Tape) : q t = pt := Quotient.sound (s := ⊤) trivial

theorem unique (y : Y) : y = pt := by
  obtain ⟨t, rfl⟩ := onto y
  exact constant t

theorem fibre (y : Y) : q ⁻¹' {y} = univ := by
  rw [unique y, funext constant, preimage_const_of_mem (mem_singleton pt)]

theorem uncountable (y : Y) : ¬ (q ⁻¹' {y}).Countable := by
  rw [fibre]
  intro h
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp h
  obtain ⟨n, hn⟩ := hf (mem_univ (fun k => !(f k k)))
  exact (Bool.eq_not_self (f n n)).mp (congrFun hn n)

theorem trace_measurable (B : Set Y) : MeasurableSet (q ⁻¹' B) := by
  rw [funext constant]
  exact measurable_const (quotient_measurable B)

theorem traces : RawTraceCompletion q :=
  fun _ _ B => (trace_measurable B).nullMeasurableSet

theorem push : rawPush q fairHaar = Measure.dirac pt := by
  apply Measure.ext
  intro B hB
  rw [rawPush_apply q traces, Measure.dirac_apply' pt hB, funext constant]
  by_cases h : pt ∈ B
  · rw [preimage_const_of_mem h, measure_univ, indicator_of_mem h]
    rfl
  · rw [preimage_const_of_notMem h, measure_empty, indicator_of_notMem h]

theorem push_probability : IsProbabilityMeasure (rawPush q fairHaar) := by
  rw [push]
  infer_instance

theorem represented : RawRepresented q (Measure.dirac pt) :=
  ⟨fairHaar, inferInstance, push⟩

def agree (n : ℕ) : Set (Tape × Tape) := {z | ∀ i : Fin n, z.1 i = z.2 i}

theorem agree_clopen (n : ℕ) : IsClopen (agree n) := by
  have e : agree n = ⋃ w : Fin n → Bool, bitCylinder w ×ˢ bitCylinder w := by
    ext z
    rw [mem_iUnion]
    change (∀ i : Fin n, z.1 i = z.2 i) ↔
      ∃ w : Fin n → Bool, (∀ i : Fin n, z.1 i = w i) ∧ (∀ i : Fin n, z.2 i = w i)
    exact ⟨fun h => ⟨fun i => z.2 i, h, fun _ => rfl⟩,
      fun ⟨_, h, k⟩ i => (h i).trans (k i).symm⟩
  rw [e]
  exact isClopen_iUnion_of_finite fun w => (bitCylinder_isClopen w).prod (bitCylinder_isClopen w)

theorem agree_budget (n : ℕ) (t : Tape) :
    fairHaar (horizontal (agree (n + 1)) t) = budget n :=
  (originalFairPrefix844 (n + 1) (fun i => t i)).trans ENNReal.inv_pow

/-- Stock index n is the printed positive index n + 1. -/
def diagTest : RawHitTest where
  levels n := agree (n + 1)
  open_levels n := (agree_clopen (n + 1)).isOpen
  budget_levels n t := (agree_budget n t).le

theorem exact_sup (n : ℕ) :
    (⨆ t, fairHaar (horizontal (diagTest.levels n) t)) = budget n := by
  change (⨆ t, fairHaar (horizontal (agree (n + 1)) t)) = _
  simp only [agree_budget, iSup_const]

theorem diag_carrier : diagTest.carrier = diagonal Tape := by
  ext z
  rw [RawHitTest.carrier, mem_iInter]
  change (∀ n : ℕ, ∀ i : Fin (n + 1), z.1 i = z.2 i) ↔ z.1 = z.2
  exact ⟨fun h => funext fun j => h j ⟨j, Nat.lt_succ_self j⟩,
    fun h _ i => congrFun h i.val⟩

theorem carrier_measurable : MeasurableSet diagTest.carrier := by
  rw [diag_carrier]
  exact isClosed_diagonal.measurableSet

theorem diag_vertical (r : Tape) : vertical diagTest.carrier r = {r} := by
  rw [diag_carrier]
  ext t
  change r = t ↔ t = r
  exact eq_comm

theorem projection (r : Tape) : q '' vertical diagTest.carrier r = {pt} := by
  rw [diag_vertical, image_singleton, constant]

theorem class_event (y : Y) : {r | y ∈ q '' vertical diagTest.carrier r} = univ := by
  ext r
  rw [mem_ofPred_eq, projection, unique y]
  exact iff_of_true (mem_singleton pt) (mem_univ r)

theorem hit (r : Tape) : rawPush q fairHaar (q '' vertical diagTest.carrier r) = 1 := by
  rw [projection, rawPush_apply q traces, fibre, measure_univ]

theorem hit_measurable :
    Measurable (fun r => rawPush q fairHaar (q '' vertical diagTest.carrier r)) := by
  simp only [hit]
  exact measurable_const

theorem expected :
    (∫⁻ r, rawPush q fairHaar (q '' vertical diagTest.carrier r) ∂fairHaar) = 1 := by
  simp only [hit, lintegral_const, measure_univ, mul_one]

theorem fails : ¬ NoRawHit q (rawPush q fairHaar) := by
  intro h
  obtain ⟨r, hr⟩ := (h diagTest).exists
  exact one_ne_zero ((hit r).symm.trans hr)

theorem printed_countability_essential_8_4_7 :
    Surjective q ∧ (∀ y, ¬ (q ⁻¹' {y}).Countable) ∧ RawTraceCompletion q ∧
    rawPush q fairHaar = Measure.dirac pt ∧ IsProbabilityMeasure (Measure.dirac pt) ∧
    RawRepresented q (Measure.dirac pt) ∧
    (∀ n, IsClopen (diagTest.levels n) ∧
      (⨆ t, fairHaar (horizontal (diagTest.levels n) t)) = budget n) ∧
    diagTest.carrier = diagonal Tape ∧
    (∀ r, q '' vertical diagTest.carrier r = {pt} ∧
      Measure.dirac pt (q '' vertical diagTest.carrier r) = 1) ∧
    ¬ NoRawHit q (Measure.dirac pt) :=
  ⟨onto, uncountable, traces, push, inferInstance, represented,
    fun n => ⟨agree_clopen (n + 1), exact_sup n⟩, diag_carrier,
    fun r => ⟨projection r, push ▸ hit r⟩, push ▸ fails⟩

theorem no_countability_free_rule :
    ¬ (∀ (Z : Type) (p : Tape → QuotientCarrier Z), Surjective p → RawTraceCompletion p →
      ∀ μ : Measure (QuotientCarrier Z), IsProbabilityMeasure μ → RawRepresented p μ → NoRawHit p μ) :=
  fun h => fails (h _ q onto traces _ push_probability ⟨fairHaar, inferInstance, rfl⟩)

#print axioms printed_countability_essential_8_4_7
#print axioms no_countability_free_rule
#print axioms carrier_measurable
#print axioms class_event
#print axioms hit_measurable
#print axioms expected

end
end InvariantsUniversality.Chapter8.ClassHitTests.Remark847
