import FirstJump.Code
import FirstJump.Tables
import FirstJump.ObservationLaw
import FirstJump.Simulation
import RR.Mass

/-! Positive strict lower cuts of the conditional probabilities.
The finite-table computations are uniform in both lengths. -/
open Set MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (rawCylinder rawCylinder_eq)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.MissingMass (split)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Enum RR.Transport RR.Universal
open FirstJump.Observations FirstJump.Attainment FirstJump.Simulation
noncomputable section
namespace FirstJump.Recovery
open scoped Classical
set_option maxHeartbeats 1000000

theorem scaled_trace {P : Record → ℕ → Prop} {s : ℕ → ℕ} (h : Test P) (u : Num s)
    (X : Record) :
    Reduces (trace (fun j => (s j : ℝ) * fairHaar.real (RR.Mass.event P X j))) X := by
  let a (k : ℕ) := 10 * k.unpair.2.unpair.1 + (k.unpair.2.unpair.2 + 1)
  let b (k : ℕ) := 10 * (k.unpair.2.unpair.2 + 1) * s k.unpair.1
  have ha : Num a := fun _ => .sum (product (.const 10) (projL .right))
    (.sum (projR .right) (.const 1))
  have hb : Num b := fun O => product (product (.const 10)
    (.sum (projR .right) (.const 1))) ((u O).comp .left)
  have t := RR.Mass.threshold_test (h.sub (fun _ => .left)) ha hb
  refine ⟨_,t,Set.ext fun k => ?_⟩
  change (a k : ℝ) < (b k : ℝ) * fairHaar.real (RR.Mass.event P X k.unpair.1) ↔
    cut k + 1/10 < (s k.unpair.1 : ℝ) * fairHaar.real (RR.Mass.event P X k.unpair.1)
  unfold cut a b
  push_cast
  conv_rhs => rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
  constructor <;> intro g <;> linarith

def extract (b : ℕ) (X : Record) : Record :=
  {j | Nat.pair (2*j.unpair.1+b) j.unpair.2 ∈ X}

theorem extract_op (b : ℕ) : Operator (extract b) :=
  test_mem (f:=fun j => Nat.pair (2*j.unpair.1+b) j.unpair.2)
    (fun _ => .pair (.sum (product (.const 2) .left) (.const b)) .right)

theorem first (t : Tape) : extract 0 (graph t) = graph (split t).1 := by
  ext j
  simp [extract,graph,split,tapeNat]

theorem second (t : Tape) : extract 1 (graph t) = graph (split t).2 := by
  ext j
  simp [extract,graph,split,tapeNat]

def outer (X : Record) := extract 0 (extract 0 (proj 1 X))
def inner (X : Record) := extract 1 (extract 0 (proj 1 X))
def last (X : Record) := extract 1 (proj 1 X)
def allInputs (X : Record) := columns (proj 0 X) (columns (outer X) (columns (inner X) (last X)))

theorem outer_op : Operator outer := (extract_op 0).comp ((extract_op 0).comp (proj_op 1))
theorem inner_op : Operator inner := (extract_op 1).comp ((extract_op 0).comp (proj_op 1))
theorem last_op : Operator last := (extract_op 1).comp (proj_op 1)
theorem allInputs_op : Operator allInputs :=
  columns_op (proj_op 0) (columns_op outer_op (columns_op inner_op last_op))

def testsWord (p : List Bool) (X : Record) :=
  prefixEvidence X (wordCode (fun i : Fin p.length => p[i.val])) p.length

theorem testsWord_exact (p : List Bool) (t : Tape) :
    testsWord p (graph t) ↔ t ∈ rawCylinder p := by
  rw [testsWord,prefix_exact,(wordCode_spec _).2,rawCylinder_eq,mem_iInter]
  exact ⟨fun h i => (congrFun h i).symm,fun h => funext fun i => (h i).symm⟩

def eventTest (p c : List Bool) (i a : ℕ) (X : Record) (j : ℕ) :=
  testsWord p (outer X) ∧ testsWord c (inner X) ∧
  chooses (extract 0 (outer X)) (last X) j.unpair.2 ∧
  nested i a (allInputs X) j.unpair.1

theorem event_test (p c : List Bool) (i a : ℕ) : Test (eventTest p c i a) := by
  have h : Test (fun X n => nested i a (allInputs X) n) :=
    Operator.comp (F:=fun Y => {n | nested i a Y n}) (nested_test i a) allInputs_op
  apply Test.and
  · exact prefix_test outer_op (fun _ => .const _) (fun _ => .const _)
  apply Test.and
  · exact prefix_test inner_op (fun _ => .const _) (fun _ => .const _)
  exact ((chooses_test ((extract_op 0).comp outer_op) last_op).sub (fun _ => .right)).and
    (h.sub (fun _ => .left))

def seenEvent (f : Tape) (i a n : ℕ) : Set ((Tape × Tape) × Tape) :=
  {w | nested i a (columns (graph f) (columns (graph w.1.1)
        (columns (graph w.1.2) (graph w.2)))) n}

theorem packed_eq (p c : List Bool) (i a : ℕ) (f : Tape) (j : ℕ) :
    RR.Mass.event (eventTest p c i a) (graph f) j =
      packed p c (tableAt j.unpair.2) (seenEvent f i a j.unpair.1) := by
  ext t
  simp only [RR.Mass.event, eventTest,allInputs,outer,inner,last,RR.Universal.left,
    RR.Universal.right,first,second,packed,seenEvent,mem_ofPred_eq,testsWord_exact,chooses_iff]

def observation (p c : List Bool) (i a : ℕ) (f : Tape) (j : ℕ) : ℝ :=
  observed (conditioned p) (conditioned c) fairHaar (fun R => (split R).1)
    (seenEvent f i a j.unpair.1) (tableAt j.unpair.2)

theorem observation_trace (p c : List Bool) (i a : ℕ) (f : Tape) :
    Reduces (trace (observation p c i a f)) (graph f) := by
  let s (k : ℕ) := 2^(p.length + c.length + k.unpair.2.unpair.1)
  have u : Num s := fun _ => twoPow (.sum (.const _) (projL .right))
  have e : observation p c i a f =
      fun j => (s j : ℝ) * fairHaar.real (RR.Mass.event (eventTest p c i a) (graph f) j) := by
    funext j
    have m : MeasurableSet (seenEvent f i a j.unpair.1) := (nested_open i a f j.unpair.1).measurableSet
    rw [observation,observed_packed p c _ m,packed_eq]
    simp only [s,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  rw [e]
  exact scaled_trace (event_test p c i a) u _

end FirstJump.Recovery
