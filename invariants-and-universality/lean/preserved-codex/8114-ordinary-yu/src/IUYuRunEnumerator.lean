import IUYuFailureRuns
import IUYuCappedRecords

open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode originalFairPrefix844)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
noncomputable section
open scoped Classical

local notation "R" => ActualTotalRecursiveIn
open Encodable
variable {O : Set (ℕ →. ℕ)} {t x : Tape} {b j a n : ℕ → ℕ}

theorem span_r (hb : R O b) (hj : R O j) :
    R O (fun i => spanAt (b i) (j i)) := by
  have h := ActualTotalRecursiveIn.comp (recursiveIn_iterated_step
    (ActualTotalRecursiveIn.right (O:=O))) (hb.pair hj)
  simp only [Function.comp_def,Nat.unpair_pair] at h
  exact projL h

theorem pos_r (hb : R O b) (hj : R O j) :
    R O (fun i => position (b i) (j i)) :=
  loop position (fun r k z => z + spanAt r k) .zero
    (.sum (projR .right) (span_r .left (projL .right))) pos_step hb hj

theorem tail_r (ha : R O a) (hj : R O j) :
    R O (fun i => a i / 2^j i) :=
  loop (fun i k => i / 2^k) (fun _ _ z => z/2)
    (by simpa using (ActualTotalRecursiveIn.id (O:=O)))
    (.comp (.divideConst (by decide)) (.comp .right .right))
    (fun _ _ => by rw [pow_succ,Nat.div_div_eq_div_mul]) ha hj

theorem failed_r (ht : physicalTapeReducesTo t x) (hj : R (tapeOracle x) j)
    (hn : R (tapeOracle x) n) (ha : R (tapeOracle x) a) :
    Check (tapeOracle x) (fun i => failed t (n i) (tailAt (j i) (a i).testBit)) := by
  have hr : R (tapeOracle x) (tapeNat t) := ht
  have e (i) : tailAt (j i) (a i).testBit = (a i / 2^j i).testBit :=
    funext fun k => (Nat.testBit_div_two_pow _ _).symm
  simp_rw [e]
  exact .eq (hr.comp (prefix_r (tail_r ha hj) hn)) .zero

theorem run_check (ht : physicalTapeReducesTo t x) (hn : R (tapeOracle x) n)
    (hb : R (tapeOracle x) b) (ha : R (tapeOracle x) a) :
    Check (tapeOracle x) (fun i => runOK t (n i) (b i) (a i).testBit) := by
  unfold runOK
  apply Check.all hn
  have hp := pos_r (hb.comp (ActualTotalRecursiveIn.left)) (ActualTotalRecursiveIn.right)
  have hs := span_r (hb.comp (ActualTotalRecursiveIn.left)) (ActualTotalRecursiveIn.right)
  refine Check.and (failed_r ht hp hs (ha.comp .left)) ?_
  apply Check.all hs
  exact (failed_r ht (hp.comp .left) .right (ha.comp (projL .left))).not

/-- Level n uses d(n+1) consecutive failures. The second index contains the
    complete numerical record of lengths and a proposed binary prefix. -/
def report (t : Tape) (d p : ℕ) :=
  let k := d * (p.unpair.1 + 1)
  let b := p.unpair.2.unpair.1
  let a := p.unpair.2.unpair.2
  if runOK t k b a.testBit then encode (tapePrefix a.testBit (position b k)) else unused

def runProgram (t : Tape) (d : ℕ) : ℕ →. ℕ := fun p => Part.some (report t d p)

theorem program_recursive (ht : physicalTapeReducesTo t x) (d : ℕ) :
    Nat.RecursiveIn (tapeOracle x) (runProgram t d) := by
  have hk : R (tapeOracle x) (fun p => d*(p.unpair.1+1)) := product (.const d) (.sum .left (.const 1))
  exact (run_check ht hk (projL .right) (projR .right)).branch
    (prefix_r (projR .right) (pos_r (projL .right) hk)) (.const unused)

theorem program_exact (t : Tape) (d n : ℕ) :
    oracleEnumeratedLevel (runProgram t d) n = runs t (d*(n+1)) := by
  ext r
  constructor
  · rintro ⟨i,w,hw,hy⟩
    simp only [runProgram,report,Nat.unpair_pair,Part.mem_some_iff] at hw
    split at hw
    · rename_i h
      have eq := encode_injective hw
      subst w
      rw [InvariantsUniversality.Chapter8.ClassHitTests.rawCylinder_at] at hy
      exact ⟨i.unpair.1,run_reads _ _ _ _ _ (fun m hm =>
        (PiNat.mem_cylinder_iff.mp hy m hm).symm) h⟩
    exact (unused_ne w hw).elim
  · rintro ⟨b,hb⟩
    let m := position b (d*(n+1))
    obtain ⟨a,_,he⟩ := bit_cover r m
    have hr := run_reads _ _ _ r a.testBit (fun i hi => (he i hi).symm) hb
    refine ⟨Nat.pair b a,tapePrefix r m,?_,by simp [rawCylinder]⟩
    simp only [runProgram,report,Nat.unpair_pair,Part.mem_some_iff,hr,ite_true]
    rw [← prefix_eq he]

theorem positive_tail : PositiveTreeTail := by
  intro t x r ht hm hr
  obtain ⟨d,hd⟩ := run_rates t hm
  obtain ⟨n,hn⟩ := hr _ (program_recursive ht d) (fun n => by rw [program_exact]; exact hd n)
  rw [program_exact] at hn
  by_contra! h
  exact hn (runs_of_miss h _)

end
end InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
