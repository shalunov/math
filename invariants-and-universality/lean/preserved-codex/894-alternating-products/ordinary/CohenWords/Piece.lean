import CohenWords.Overspend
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

variable {F H : Tape → PartTape} {d m : ℕ → ℕ}

def Total (Y : PartTape) := ∀ i, Y i 0 ∨ Y i 1
theorem data_total (x : Tape) : Total (data x) := by
  intro i
  cases h : x i <;> simp [data,tapeNat,h]

theorem total_pi (u : Given B F) : PiThree B {r | Total (F r)} :=
  ((u.read .id .zero).or (u.read .id (.const 1))).sigma.all

theorem total_iff (e : ℕ) (x : Tape) :
    Total (run e (data x)) ↔ ∃ y, run e (data x) = data y := by
  constructor
  · intro h
    let y : Tape := fun i => decide (run e (data x) i 1)
    refine ⟨y,(computes_iff y x e).mpr fun i => ?_⟩
    by_cases a : run e (data x) i 1
    · simpa only [y,tapeNat,decide_eq_true a,Bool.toNat_true] using a
    simpa only [y,tapeNat,decide_eq_false a,Bool.toNat_false] using (h i).resolve_right a
  rintro ⟨y,g⟩
  rw [g]
  exact data_total _

def Correct (X : PartTape) (Z : Tape) (e : ℕ) :=
  ∀ i, run e X i (tapeNat Z i)
theorem correct_pi (u : Given B F) (v : Z ≤ₜ B) (e : ℕ) :
    PiThree B {r | Correct (F r) Z e} := (u.exec (.const e) .id v).sigma.all
theorem noncompute_pi (u : Given B F) (v : Z ≤ₜ B) :
    PiThree B {r | ∀ e, ¬ Correct (F r) Z e} := by
  have l := (sigma_not (U:=fun r e i => run e (F r) i (tapeNat Z i))
    (u.exec .left .right (.comp v .right))).all
  exact l.congr fun r => by simp only [mem_ofPred_eq,Correct,not_forall]

theorem not_le (X Z : Tape) : (∀ e, ¬ Correct (data X) Z e) ↔ ¬ Z ≤ₜ X := by
  rw [le_iff_program,not_exists]
  exact forall_congr' fun e => not_congr (computes_iff Z X e).symm

/-- A single possible failure for fixed forward and reverse programs.
Oracles are always the given B for the forward program and A joined with the
actual computed V for the test and the reverse program. -/
def Piece (A B Z : Tape) (e f d : ℕ) : Set Tape :=
  {r | ∃ V S, run e (data (B ⊔ₜ r)) = data V ∧ run f (data (B ⊔ₜ r)) = data S ∧
    MartinLofRelative (A ⊔ₜ V) S ∧ run d (data (A ⊔ₜ V ⊔ₜ S)) = data Z ∧ ¬ Z ≤ₜ A ⊔ₜ V}

theorem piece_pi (a : A ≤ₜ B) (z : Z ≤ₜ B) (e f d : ℕ) :
    PiThree B (Piece A B Z e f d) := by
  have l := (given_join B).fixed e
  have t := (given_join B).fixed f
  have v := (given_left a).merge l
  apply ((total_pi l).inter ((total_pi t).inter ((passes_pi v t).inter
    ((correct_pi (v.merge t) z d).inter (noncompute_pi v z))))).congr
  intro r
  simp only [mem_inter_iff,mem_ofPred_eq,total_iff]
  constructor
  · rintro ⟨⟨x,h⟩,⟨y,k⟩,p,q,b⟩
    simp only [h,k,merge_data,passes_exact,not_le] at p q b
    exact ⟨x,y,h,k,p,(computes_iff _ _ _).mpr q,b⟩
  rintro ⟨x,y,h,k,p,q,b⟩
  refine ⟨⟨_,h⟩,⟨_,k⟩,?_⟩
  simp only [h,k,merge_data,passes_exact,not_le]
  exact ⟨p,(computes_iff _ _ _).mp q,b⟩

theorem failure_eq (A B Z : Tape) :
    {r | ¬ Recover A B Z r} = ⋃ e, ⋃ f, ⋃ d, Piece A B Z e f d := by
  ext r
  simp only [mem_ofPred_eq,Recover,not_forall,mem_iUnion]
  constructor
  · rintro ⟨x,y,h,k,p,q,b⟩
    obtain ⟨e,u⟩ := program_of_le h
    obtain ⟨f,v⟩ := program_of_le k
    obtain ⟨d,w⟩ := program_of_le q
    exact ⟨e,f,d,x,y,u,v,p,w,b⟩
  rintro ⟨e,f,d,x,y,u,v,p,w,b⟩
  exact ⟨x,y,le_iff_program.mpr ⟨e,u⟩,le_iff_program.mpr ⟨f,v⟩,
    p,le_iff_program.mpr ⟨d,w⟩,b⟩

end CohenWords
