import CohenWords.Complexity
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

abbrev PartTape := ℕ → ℕ → Prop
def data (X : Tape) : PartTape := fun n v => tapeNat X n = v
def Given (B : Tape) (F : Tape → PartTape) :=
    Opens B (fun r k => F r k.unpair.1 k.unpair.2)
variable {F H : Tape → PartTape} {d m : ℕ → ℕ}

theorem Given.read (h : Given B F) (a : R (tapeOracle B) f) (b : R (tapeOracle B) g) :
    Opens B (fun r i => F r (f i) (g i)) := by
  simpa only [Nat.unpair_pair] using Opens.sub h (a.pair b)

theorem given_left (l : A ≤ₜ B) : Given B (fun _ => data A) :=
  op_check (Check.eq (.comp l .left) .right)
theorem given_right (B : Tape) : Given B (fun r => data r) := by
  let E (i : ℕ) := i.unpair.1.unpair.1 < i.unpair.2.unpair.1 ∧
    tapeNat i.unpair.2.unpair.2.testBit i.unpair.1.unpair.1 = i.unpair.1.unpair.2
  have u : Check (tapeOracle B) E := (Check.lt (projL .left) (projL .right)).and
    (Check.eq (digit_r (projR .right) (projL .left)) (projR .left))
  refine ⟨_,semi_check u,fun r i => ?_⟩
  simp only [E,Nat.unpair_pair,data]
  constructor
  · intro e
    obtain ⟨w,g,t⟩ := cover r (i.unpair.1 + 1)
    have l : i.unpair.1 < w.unpair.1 := by omega
    exact ⟨w,t,l,(t _ l).symm.trans e⟩
  rintro ⟨w,t,l,e⟩
  exact (t _ l).trans e

def merged (X Y : PartTape) : PartTape :=
  fun n v => (n % 2 = 0 ∧ X (n/2) v) ∨ (n % 2 ≠ 0 ∧ Y (n/2) v)
theorem merge_data (X Y : Tape) : merged (data X) (data Y) = data (X ⊔ₜ Y) := by
  funext n v
  by_cases h : n % 2 = 0 <;> simp [merged,data,tapeNat,InvariantsUniversality.Chapter8.MissingMass.join,h]
theorem Given.merge (h : Given B F) (k : Given B H) :
    Given B (fun r => merged (F r) (H r)) := by
  have u : Check (tapeOracle B) (fun i : ℕ => i.unpair.1 % 2 = 0) :=
    Check.eq (.comp (.modConst (by decide)) .left) .zero
  have d : R (tapeOracle B) (fun i : ℕ => i.unpair.1 / 2) :=
    .comp (.divideConst (by decide)) .left
  exact ((op_check u).and (h.read d .right)).or ((op_check u.not).and (k.read d .right))

theorem given_join (B : Tape) : Given B (fun r => data (B ⊔ₜ r)) := by
  simpa only [merge_data] using (given_left (.refl B)).merge (given_right B)

def Named (X : PartTape) (m n : ℕ) := ∀ i < n, X i (tapeNat m.testBit i)
theorem Given.named (h : Given B F) (a : R (tapeOracle B) f) (b : R (tapeOracle B) g) :
    Opens B (fun r i => Named (F r) (f i) (g i)) :=
  op_all (U:=fun r i j => F r j (tapeNat (f i).testBit j)) b
    (h.read .right (digit_r (a.comp .left) .right))

/-- Finite certificates in the book evaluator. Missing oracle answers may
stall a computation and there is no default value on a stalled input. -/
def run (e : ℕ) (X : PartTape) : PartTape :=
  fun i v => ∃ t m : ℕ, Valid m.testBit t ∧ row t (tag (exprAt e)) i v ∧ Named X m t

theorem run_iff (x : Tape) (e i v : ℕ) :
    run e (data x) i v ↔ Evaluates (tapeNat x) (exprAt e) i v := by
  rw [← records_exact]
  constructor
  · rintro ⟨t,m,h,r,u⟩
    exact ⟨t,valid_transfer h (fun j hj => (u j hj).symm),r⟩
  rintro ⟨t,h,r⟩
  obtain ⟨m,_,p⟩ := bit_cover x t
  have g (j) (hj : j < t) : tapeNat m.testBit j = tapeNat x j :=
    congrArg Bool.toNat (p j hj)
  exact ⟨t,m,valid_transfer h (fun j hj => (g j hj).symm),r,fun j hj => (g j hj).symm⟩

theorem Given.exec (h : Given B F) (u : R (tapeOracle B) d)
    (a : R (tapeOracle B) f) (b : R (tapeOracle B) g) :
    Opens B (fun r i => run (d i) (F r) (f i) (g i)) := by
  unfold run
  apply op_ex
  apply op_ex
  apply Opens.and (op_check (valid_mask .right (projR .left)))
  exact (op_check (check_row (projR .left)
    (FirstJump.Prescribed.expr_tag (drec u)) (drec a) (drec b))).and (h.named .right (projR .left))
where
  drec {c} (t : R (tapeOracle B) c) := t.comp (projL .left)

theorem Given.fixed (h : Given B F) (e : ℕ) :
    Given B (fun r => run e (F r)) := h.exec (.const e) .left .right

theorem program_of_le (l : X ≤ₜ Y) : ∃ e, run e (data Y) = data X := by
  obtain ⟨e,h⟩ := (tape_evaluator_exact Y (fun i => Part.some (tapeNat X i))).mp l
  exact ⟨e,funext fun i => funext fun v => propext
    ((run_iff _ _ _ _).trans ((h _ _).trans (Part.mem_some_iff.trans eq_comm)))⟩

theorem computes_iff (X Y : Tape) (e : ℕ) :
    run e (data Y) = data X ↔ ∀ i, run e (data Y) i (tapeNat X i) := by
  constructor
  · rintro h
    rw [h]
    exact fun _ => rfl
  intro h
  funext i v
  exact propext ⟨fun u => evaluates_unique ((run_iff _ _ _ _).mp (h i))
    ((run_iff _ _ _ _).mp u),fun k => (show tapeNat X i = v from k) ▸ h i⟩

theorem le_iff_program : X ≤ₜ Y ↔ ∃ e, run e (data Y) = data X := by
  refine ⟨program_of_le,?_⟩
  rintro ⟨e,h⟩
  apply (tape_evaluator_exact Y (fun i => Part.some (tapeNat X i))).mpr
  refine ⟨e,fun i v => ?_⟩
  rw [← run_iff,h,data,Part.mem_some_iff,eq_comm]

end CohenWords
