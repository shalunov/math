import FirstJump.Observations
import FirstJump.Conditioned
import Mathlib.MeasureTheory.Measure.WithDensity
import PrintedRawMissingFairSplit841

/-! Express the conditional observations of §6 as scaled masses of events
on one fair tape.  All occurrences of the input prefix use the R-coordinate
alone.  No computation of the successful set of pairs is involved. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace FirstJump.Observations

variable {ω : Measure Tape} [IsProbabilityMeasure ω]
  {V : Set ((Tape × Tape) × Tape)} {r : Tape → Tape}

/-- The selected region in the three independent variables, before
requiring the outer and inner conditioning prefixes. -/
def observedRegion (r : Tape → Tape) (q : Selector)
    (V : Set ((Tape × Tape) × Tape)) : Set ((Tape × Tape) × Tape) :=
  {a | a.2 ∈ selected q (r a.1.1) ∧ a ∈ V}

theorem observedRegion_measurable (hr : Measurable r) (q : Selector)
    (hV : MeasurableSet V) : MeasurableSet (observedRegion r q V) := by
  let S := {w : Word q.l × Word q.k | q.table w.1 = some w.2}
  have hm : Measurable (fun a : (Tape × Tape) × Tape => (bits q.l (r a.1.1), bits q.k a.2)) :=
    ((measurable_bits q.l).comp (hr.comp (measurable_fst.comp measurable_fst))).prodMk
      ((measurable_bits q.k).comp measurable_snd)
  exact (hm (Set.to_countable S).measurableSet).inter hV

theorem observed_region (μ ν : Measure Tape) (hr : Measurable r) (q : Selector)
    (hV : MeasurableSet V) :
    observed μ ν ω r V q =
      2^q.k * ((μ.prod ν).prod ω).real (observedRegion r q V) := by
  have m := observedRegion_measurable hr q hV
  have e : ((μ.prod ν).prod ω).real (observedRegion r q V) =
      ∫ p, ω.real (Prod.mk p ⁻¹' observedRegion r q V) ∂μ.prod ν := by
    rw [Measure.real, Measure.prod_apply m]
    exact (integral_toReal (measurable_measure_prodMk_left m).aemeasurable
      (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)).symm
  rw [e, ← integral_const_mul]
  rfl

/-- Exactly three independent samples are extracted by two fair splits. -/
def unpack (D : Tape → Tape × Tape) (t : Tape) : (Tape × Tape) × Tape :=
  (D (D t).1,(D t).2)

theorem unpack_preserves {D : Tape → Tape × Tape}
    (hd : MeasurePreserving D ω (ω.prod ω)) :
    MeasurePreserving (unpack D) ω ((ω.prod ω).prod ω) :=
  (hd.prod (MeasurePreserving.id ω)).comp hd

/-- Law of a three-coordinate event when the first two coordinates are
restricted to measurable sets of known dyadic mass. -/
theorem conditioned_region {D : Tape → Tape × Tape}
    (hd : MeasurePreserving D ω (ω.prod ω))
    {A B : Set Tape} {a b : ℕ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ma : ω.real A = ((2 : ℝ)^a)⁻¹) (mb : ω.real B = ((2 : ℝ)^b)⁻¹)
    (hr : Measurable r) (q : Selector) (hV : MeasurableSet V) :
    observed ((ω A)⁻¹ • ω.restrict A) ((ω B)⁻¹ • ω.restrict B) ω r V q =
      2^(a+b+q.k) * ω.real {t |
        (D (D t).1).1 ∈ A ∧ (D (D t).1).2 ∈ B ∧
        (D t).2 ∈ selected q (r (D (D t).1).1) ∧ (D (D t).1,(D t).2) ∈ V} := by
  let H := observedRegion r q V ∩ ((A ×ˢ B) ×ˢ univ)
  have hH : MeasurableSet H :=
    (observedRegion_measurable hr q hV).inter ((hA.prod hB).prod MeasurableSet.univ)
  have eq : {t | (D (D t).1).1 ∈ A ∧ (D (D t).1).2 ∈ B ∧
        (D t).2 ∈ selected q (r (D (D t).1).1) ∧ (D (D t).1,(D t).2) ∈ V} =
      unpack D ⁻¹' H := by
    ext t
    simp only [mem_ofPred_eq, mem_preimage, H, mem_inter_iff, unpack, mem_prod,
      observedRegion, mem_univ, and_true]
    exact ⟨fun e => ⟨e.2.2,e.1,e.2.1⟩,fun e => ⟨e.2.1,e.2.2,e.1⟩⟩
  have am : ((ω A)⁻¹).toReal = (2 : ℝ)^a := by
    rw [ENNReal.toReal_inv, ← measureReal_def, ma, inv_inv]
  have bm : ((ω B)⁻¹).toReal = (2 : ℝ)^b := by
    rw [ENNReal.toReal_inv, ← measureReal_def, mb, inv_inv]
  rw [eq, (unpack_preserves hd).measureReal_preimage hH.nullMeasurableSet,
    observed_region _ _ hr q hV, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_restrict, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.restrict_prod_eq_prod_univ, measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, am, bm, measureReal_restrict_apply' ((hA.prod hB).prod
      MeasurableSet.univ), pow_add, pow_add]
  unfold H
  ac_rfl

open FirstJump.Attainment (conditioned)
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (rawCylinder rawCylinder_closed rawCylinder_eq)
open InvariantsUniversality.Chapter8.ClassHitTests (originalFairPrefix844 rawCylinder_open)
open InvariantsUniversality.Chapter8.MissingMass (split split_continuous split_measurePreserving)

theorem fairHaar_fair : Fair fairHaar := by
  intro k w
  rw [measureReal_def, originalFairPrefix844]
  simp

private theorem raw_mass (p : List Bool) :
    fairHaar.real (rawCylinder p) = ((2:ℝ)^p.length)⁻¹ := by
  have e : rawCylinder p = {x : Tape | ∀ i : Fin p.length, x i = p[i.val]} := by
    rw [rawCylinder_eq]
    ext x
    simp
  rw [e]
  exact fairHaar_fair p.length (fun i => p[i.val])

/-- A single fair tape t supplies (R,s) and u.  These are all the tests
needed to obtain the unnormalized observation probability. -/
def packed (p c : List Bool) (q : Selector) (V : Set ((Tape × Tape) × Tape)) : Set Tape :=
  {t | let R := (split (split t).1).1
       let s := (split (split t).1).2
       let u := (split t).2
       R ∈ rawCylinder p ∧ s ∈ rawCylinder c ∧
         u ∈ selected q (split R).1 ∧ ((R,s),u) ∈ V}

/-- The two laws in this statement are definitionally the normalized
restrictions to the outer and inner cylinders. -/
theorem observed_packed (p c : List Bool) (q : Selector) (hV : MeasurableSet V) :
    observed (conditioned p) (conditioned c) fairHaar (fun R => (split R).1) V q =
        2^(p.length+c.length+q.k) * fairHaar.real (packed p c q V) :=
  conditioned_region split_measurePreserving
    (rawCylinder_closed p).measurableSet (rawCylinder_closed c).measurableSet
    (raw_mass p) (raw_mass c) split_continuous.fst.measurable q hV

/-- Finite table lookup preserves openness, even when some rows are blank. -/
theorem packed_open (p c : List Bool) (q : Selector) (hV : IsOpen V) :
    IsOpen (packed p c q V) := by
  let S := {w : Word q.l × Word q.k | q.table w.1 = some w.2}
  have b (k : ℕ) : Continuous (bits k) := continuous_pi fun i => continuous_apply i.val
  have d : Continuous (unpack split) :=
    (split_continuous.comp split_continuous.fst).prodMk split_continuous.snd
  have t := ((b q.l).comp (split_continuous.fst.comp d.fst.fst)).prodMk ((b q.k).comp d.snd)
  exact ((rawCylinder_open p).preimage d.fst.fst).inter
    (((rawCylinder_open c).preimage d.fst.snd).inter
      (((isOpen_discrete S).preimage t).inter (hV.preimage d)))

end FirstJump.Observations
