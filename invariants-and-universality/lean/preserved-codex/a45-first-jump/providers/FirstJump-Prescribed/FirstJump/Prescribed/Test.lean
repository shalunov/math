import FirstJump.Prescribed.Halting
import RR.Prediction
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
noncomputable section
namespace FirstJump.Prescribed
local notation "R" => ActualTotalRecursiveIn
variable {O : Set (ℕ →. ℕ)} {x y b g r : Tape} {a c : ℕ → ℕ} {P Q : ℕ → Prop}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open RR.Prediction

def Matches (b r : Tape) (e : ℕ) :=
  ∀ i < e, Evaluates (tapeNat b) (exprAt e) i (tapeNat r i)

def reports (b : Tape) (k m : ℕ) := Matches b m.testBit (k + 2)

theorem expr_tag (h : R O a) : R O (fun n => tag (exprAt (a n))) := by
  have t := (RR.Compiler.prim RR.Compiler.stack_pr O).comp
    (ActualTotalRecursiveIn.comp .succ (.pair h .zero))
  simpa only [Function.comp_def,stack_single] using t

theorem test_semi (b : Tape) :
    Semi (tapeOracle b) (fun n => reports b n.unpair.1 n.unpair.2) := by
  simp only [reports,Matches,← records_exact,records]
  apply semi_all (.sum .left (.const 2))
  apply semi_ex
  exact semi_check ((check_valid .right).and (check_row .right
    (expr_tag (.sum (projL (projL .left)) (.const 2))) (projR .left)
      (digit_r (projR (projL .left)) (projR .left))))

theorem tape_eq {x y : Tape} {i : ℕ} (h : tapeNat x i = tapeNat y i) : x i = y i := by
  unfold tapeNat at h
  cases e : x i <;> cases f : y i <;> simp [e,f] at h ⊢

theorem unique (b : Tape) (k m l : ℕ) (p : reports b k m) (q : reports b k l) :
    word k m = word k l :=
  prefix_eq fun i hi => tape_eq (evaluates_unique (p i hi) (q i hi))

theorem row_tail (b : Tape) (l : ℕ) :
    fairHaar (⋃ j : ℕ, hits (reports b) (j+l)) ≤ fairTestBudget l :=
  tail_mass (unique b) l

theorem match_hit {k : ℕ} (h : Matches b r (k + 2)) : r ∈ hits (reports b) k := by
  obtain ⟨m,_,hm⟩ := bit_cover r (k + 2)
  refine ⟨m,fun i hi => ?_,?_⟩
  · have e : tapeNat m.testBit i = tapeNat r i := congrArg Bool.toNat (hm i hi)
    rw [e]
    exact h i hi
  rw [word,prefix_eq hm]
  simp [rawCylinder,prefix_length]

theorem finite_matches (l : ActualTuringLe b x) (h : MartinLofRelative x r) :
    ∃ N, ∀ e ≥ N, ¬ Matches b r e := by
  have u : MartinLofRelative b r := fun f d => h f (recursive_oracle_mono l d)
  obtain ⟨k,a⟩ := prediction (test_semi b) (unique b) u
  refine ⟨k+2,fun e t z => a (e-2) (by omega) (match_hit ?_)⟩
  rwa [show e-2+2=e by omega]

end FirstJump.Prescribed
