import CohenWords.Mixture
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

theorem empty_fit (y : Tape) : Fits y 0 := by simp [Fits]
theorem small_iff (Tst : ℕ → ℕ → Prop) (x : Tape) (m i n : ℕ) :
    fairTestBudget m < fairHaar (chunk Tst x i 0 n).carrier ↔
    2^n < (chunk Tst x i 0 n).card * 2^(m+1) := by
  rw [← ENNReal.toReal_lt_toReal (by unfold fairTestBudget;finiteness) (measure_ne_top _ _)]
  unfold fairTestBudget chunk
  rw [← measureReal_def,tile_mass,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
    inv_pow,← one_div,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

theorem budget_open (p : Opens X P) (m : ℕ) :
    Opens X (fun x i => fairTestBudget m < fairHaar {y | P (x ⊔ₜ y) i}) := by
  obtain ⟨E,d,s⟩ := p.stages
  have h : Opens X (fun x i => ∃ n a, Named (data x) a n ∧
      2^n < (chunk E a.testBit i 0 n).card * 2^(m+1)) := by
    apply op_ex
    apply op_ex
    exact ((given_right X).named .right (projR .left)).and
      (op_check (Check.lt (twoPow (projR .left)) (product
        (chunk_count d .right (projL .left) .zero (projR .left)) (.const _))))
  apply h.congr
  intro x i
  have e := section_union x i 0 s
  simp only [empty_fit,true_and] at e
  rw [e,(chunk_mono _ _ _ _).directed_le.measure_iUnion,lt_iSup_iff]
  apply exists_congr
  intro n
  rw [small_iff]
  constructor
  · rintro ⟨a,k,t⟩
    rw [chunk_eq (x':=a.testBit) (fun i u => tape_eq (k i u))]
    exact t
  intro t
  obtain ⟨a,_,g⟩ := bit_cover x n
  exact ⟨a,fun i u => congrArg Bool.toNat (g i u).symm,by rw [chunk_eq g];exact t⟩

def inBin (r : ℕ) (x z : Tape) (k : ℕ) := Atom r x (addr k z)
def forever (r : ℕ) (x z : Tape) := ⋂ k, inBin r x z k

theorem inBin_limit (r : ℕ) (x z : Tape) :
    Tendsto (fun k => fairHaar (inBin r x z k)) atTop (nhds (fairHaar (forever r x z))) := by
  apply tendsto_measure_iInter_atTop (s:=inBin r x z)
  · exact fun _ => (atom_open _ _ _).measurableSet.nullMeasurableSet
  · intro k m u y t
    exact (atom_iff _ _ _ _ _).mpr fun i h => (atom_iff _ _ _ _ _).mp t i (h.trans_le u)
  exact ⟨0,measure_ne_top _ _⟩

def Match (r k : ℕ) (z : Tape) (x : Tape) (i : ℕ) :=
  (∀ j < k, run r (data x) j (tapeNat z j)) ∧ run r (data x) i.unpair.1 i.unpair.2

theorem match_open (r k : ℕ) (z x : Tape) : Opens x (Match r k z) := by
  obtain ⟨a,_,u⟩ := bit_cover z k
  have h := (given_right x).fixed r
  have t := op_all (f:=fun _ => k)
    (U:=fun y _ i => run r (data y) i (tapeNat a.testBit i))
    (.const k) (h.read .right (digit_r (.const a) .right))
  apply (t.and (h.read .left .right)).congr
  intro y i
  unfold Match
  exact and_congr_left' (forall_congr' fun j => forall_congr' fun l =>
    by rw [show tapeNat a.testBit j = tapeNat z j from congrArg Bool.toNat (u j l)])

def vote (r k m : ℕ) (x z : Tape) (i v : ℕ) :=
  fairTestBudget m < fairHaar {y | Match r k z (x ⊔ₜ y) (Nat.pair i v)}

theorem votes (r k m : ℕ) (x z : Tape) :
    Semi (tapeOracle x) (fun p => vote r k m x z p.unpair.1 p.unpair.2) := by
  simp only [vote,Nat.pair_unpair]
  exact (budget_open (match_open r k z x) m).at_base

end CohenWords
