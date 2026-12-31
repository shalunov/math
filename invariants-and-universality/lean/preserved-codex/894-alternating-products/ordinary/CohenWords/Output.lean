import CohenWords.Baire
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split_join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
open Filter
noncomputable section
namespace CohenWords
local notation "R" => ActualTotalRecursiveIn
local notation "D" => ActualDegrees
local notation "δ" => actualDegree
local infixl:65 " ⊔ₜ " => fun x y => join (x,y)
local infix:50 " ≤ₜ " => ActualTuringLe
set_option maxHeartbeats 2500000
set_option maxRecDepth 4400
variable {A B G Z V S W T X Y : Tape}

open FirstJump.Prescribed (Fits fits_self cover fits_mask tape_eq)
variable {P Q : Tape → ℕ → Prop} {f g : ℕ → ℕ} {U : Tape → ℕ → ℕ → Prop}

open Letter
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at rawCylinder_open)
open InvariantsUniversality.Chapter8.MissingMass (join_continuous)
variable {Tst : ℕ → ℕ → Prop} {i w n j : ℕ}

open Encodable
variable {a b c d e h : ℕ → ℕ} {k m r : ℕ}

open InvariantsUniversality.Chapter8.MissingMass (split split_continuous)
def priorTape (x : Tape) := (split x).1
theorem prior_join (x y : Tape) : priorTape (x ⊔ₜ y) = x := by
  unfold priorTape;rw [split_join]
theorem prior_meas : Measurable priorTape := split_continuous.fst.measurable

def out (e : ℕ) (x : Tape) : Tape := fun i => decide (run e (data x) i 1)
theorem out_eq {e : ℕ} (p : run e (data X) = data Y) : out e X = Y := by
  funext i
  cases t : Y i <;> simp [out,p,data,tapeNat,t]

theorem run_meas (e i v : ℕ) : MeasurableSet {x | run e (data x) i v} :=
  ((((given_right (fun _ => false)).fixed e).read (.const i) (.const v)).topology 0).measurableSet

theorem out_meas (e : ℕ) : Measurable (out e) := by
  apply Measurable.of_eval
  intro i
  rw [show (fun x => out e x i) = (fun x => if run e (data x) i 1 then true else false) by
    funext x;by_cases g : run e (data x) i 1 <;> simp [out,g]]
  exact Measurable.ite (run_meas e i 1) measurable_const measurable_const

variable {x y : Tape → Tape}
theorem join_meas (u : Measurable x) (v : Measurable y) :
    Measurable (fun t => x t ⊔ₜ y t) := join_continuous.measurable.comp (u.prodMk v)

theorem le_meas (u : Measurable x) (v : Measurable y) :
    MeasurableSet {t | x t ≤ₜ y t} := by
  simp_rw [← tape_compiler]
  exact compilesTape_measurable _ _ u v

theorem ml_meas (u : Measurable x) (v : Measurable y) :
    MeasurableSet {t | MartinLofRelative (x t) (y t)} :=
  martinLofRelative_borel.preimage (u.prodMk v)

theorem computes_meas (e : ℕ) (u : Measurable x) (v : Measurable y) :
    MeasurableSet {t | run e (data (x t)) = data (y t)} := by
  simp_rw [computes_iff]
  apply meas_all
  intro i
  have a : Measurable (fun t => tapeNat (y t) i) :=
    (measurable_of_countable Bool.toNat).comp ((measurable_pi_apply i).comp v)
  have s : {t | run e (data (x t)) i (tapeNat (y t) i)} =
      {t | ∃ j, tapeNat (y t) i = j ∧ run e (data (x t)) i j} := by ext;simp
  rw [s]
  apply meas_exists
  exact fun j => (measurableSet_eq_fun a measurable_const).inter ((run_meas e i j).preimage u)

def checkOutput (e : ℕ) (x : Tape) := run e (data x) = data (out e x)
theorem check_meas (e : ℕ) : MeasurableSet {x | checkOutput e x} :=
  computes_meas e measurable_id (out_meas e)

def outside (l : Letter) (A : Tape) (r e f : ℕ) (J : ℕ → ℕ → Prop) (n : ℕ) (x : Tape) :=
  ∀ d j, J (Nat.pair n d) j → ¬ forward l A r e f x (key n d j)

theorem outside_meas (l : Letter) (A : Tape) (r e f : ℕ) (J : ℕ → ℕ → Prop) (n : ℕ) :
    MeasurableSet {x | outside l A r e f J n x} := by
  unfold outside
  apply meas_all
  intro d
  apply meas_all
  intro j
  by_cases p : J (Nat.pair n d) j
  · simp only [p,true_implies]
    exact ((forward_open l A r e f).topology _).measurableSet.compl
  simp [p]

end CohenWords
