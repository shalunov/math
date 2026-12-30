import FirstJump.Prescribed.Open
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

theorem query (x y : Tape) (i : ℕ) :
    tapeNat (join (x,y)) i =
      if i % 2 = 0 then tapeNat x (i / 2) else tapeNat y (i / 2) := by
  simp only [tapeNat,join,apply_ite Bool.toNat]

theorem query_r (ha : R (tapeOracle b) a) (hc : R (tapeOracle b) c) :
    R (tapeOracle b) (fun i => tapeNat (join (b,(a i).testBit)) (c i)) := by
  have div : R (tapeOracle b) (fun i => c i / 2) := .comp (.divideConst (by decide)) hc
  have rem : R (tapeOracle b) (fun i => c i % 2) := .comp (.modConst (by decide)) hc
  simp only [query]
  exact .branchZero rem (lookup div) (digit_r ha div)

def Evidence (b : Tape) (i w t m v : ℕ) :=
  t ≤ w.unpair.1 ∧ Valid m.testBit t ∧ row t (tag (stack i.unpair.1)) i.unpair.2 v ∧
    ∀ k < t, tapeNat m.testBit k = tapeNat (join (b,w.unpair.2.testBit)) k

theorem evidence_r {i w t m v : ℕ → ℕ} (a : R (tapeOracle b) i) (c : R (tapeOracle b) w)
    (d : R (tapeOracle b) t) (e : R (tapeOracle b) m) (f : R (tapeOracle b) v) :
    Check (tapeOracle b) (fun z => Evidence b (i z) (w z) (t z) (m z) (v z)) := by
  apply (Check.le d (projL c)).and
  apply (valid_mask e d).and
  apply (check_row d ((RR.Compiler.prim RR.Compiler.stack_pr _).comp (projL a)) (projR a) f).and
  exact Check.all (F:=fun z k => tapeNat (m z).testBit k =
      tapeNat (join (b,(w z).unpair.2.testBit)) k) d
    (.eq (digit_r (e.comp .left) .right) (query_r ((projR c).comp .left) .right))

def question (b : Tape) (p : ℕ) := ∃ t m v, Evidence b p.unpair.1 p.unpair.2 t m v

theorem question_semi (b : Tape) : Semi (tapeOracle b) (question b) := by
  unfold question
  apply semi_ex
  apply semi_ex
  apply semi_ex
  exact semi_check (evidence_r (projL (projL (projL .left))) (projR (projL (projL .left)))
    (projR (projL .left)) (projR .left) .right)

theorem prefix_join (b : Tape) {w : ℕ} (h : Fits g w) {i : ℕ} (e : i < w.unpair.1) :
    tapeNat (join (b,g)) i = tapeNat (join (b,w.unpair.2.testBit)) i := by
  rw [query,query,h _ (by omega : i / 2 < w.unpair.1)]

theorem halts_iff (b g : Tape) (i : ℕ) :
    Meets (sectionAt (question b) i) g ↔ jumpTape (join (b,g)) i = true := by
  simp only [Meets,sectionAt,question,Nat.unpair_pair,jumpTape_spec,← records_exact,records]
  constructor
  · rintro ⟨w,h,t,m,v,l,a,c,u⟩
    exact ⟨v,t,valid_transfer a (fun k e => (u k e).trans (prefix_join b h (e.trans_le l)).symm),c⟩
  rintro ⟨v,t,a,c⟩
  obtain ⟨w,l,h⟩ := cover g t
  obtain ⟨m,_,e⟩ := bit_cover (join (b,g)) t
  have z : ∀ i < t, tapeNat m.testBit i = tapeNat (join (b,g)) i :=
    fun i hi => congrArg Bool.toNat (e i hi)
  exact ⟨w,h,t,m,v,l.ge,valid_transfer a (fun i hi => (z i hi).symm),c,
    fun i hi => (z i hi).trans (prefix_join b h (hi.trans_le l.ge))⟩

theorem generic_jump (h : Generic b g) :
    ActualTuringLe (jumpTape (join (b,g))) (join (jumpTape b,g)) := by
  have d := (decision h (question_semi b)).congr (Q:=fun i => jumpTape (join (b,g)) i = true)
    (halts_iff b g)
  have e : tapeNat (jumpTape (join (b,g))) =
      fun i => flag (jumpTape (join (b,g)) i = true) := by
    funext i
    unfold tapeNat flag
    cases jumpTape (join (b,g)) i <;> simp
  change R _ (tapeNat (jumpTape (join (b,g))))
  rw [e]
  exact d

end FirstJump.Prescribed
