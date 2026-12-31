import CohenWords.Program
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

/-- An overspend certificate involves only a finite oracle prefix. -/
def excessive (x : Tape) (e l n : ℕ) :=
  2^n < (stage x (tag (exprAt e)) l n).card * 2^(l+1)

theorem too_much (x : Tape) (e l n : ℕ) :
    excessive x e l n ↔ fairTestBudget l < fairHaar (stage x (tag (exprAt e)) l n).carrier := by
  rw [← ENNReal.toReal_lt_toReal (by unfold fairTestBudget; finiteness) (measure_ne_top _ _)]
  unfold excessive fairTestBudget stage
  rw [← measureReal_def,tile_mass,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
    inv_pow,← one_div,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

theorem finite_overspend (x : Tape) (e l : ℕ) :
    (∃ n, excessive x e l n) ↔
    fairTestBudget l < fairHaar (oracleEnumeratedLevel (denote (tapeNat x) (exprAt e)) l) := by
  rw [← stages_exact,(stage_mono x (tag (exprAt e)) l).directed_le.measure_iUnion,lt_iSup_iff]
  exact exists_congr (too_much _ _ _)

theorem stage_local {a b : Tape} {n : ℕ} (u : ∀ i < n, tapeNat a i = tapeNat b i)
    (e l : ℕ) : stage a e l n = stage b e l n := by
  have t {x y : Tape} (h : ∀ i < n, tapeNat x i = tapeNat y i) (z : Tape)
      (s : seen x e l n z) : seen y e l n z := by
    obtain ⟨w,p,d,q,v,g⟩ := s
    exact ⟨w,p,d,q,valid_transfer v (fun i b => h i (b.trans q)),g⟩
  exact congrArg (tiles n) (funext fun z => propext ⟨t u z,t (fun i b => (u i b).symm) z⟩)

theorem finite_seen {p : ℕ → ℕ} (a : R (tapeOracle B) m) (e : R (tapeOracle B) d)
    (l : R (tapeOracle B) f) (n : R (tapeOracle B) g) (b : R (tapeOracle B) p) :
    Check (tapeOracle B) (fun i => seen (m i).testBit (d i) (f i) (g i) (p i).testBit) := by
  unfold seen
  apply Check.ex n
  apply Check.ex (n.comp .left)
  apply Check.and (valid_mask (a.comp (projL .left)) .right)
  apply Check.ex (n.comp (projL .left))
  exact check_row (projR .left) (e.comp (projL (projL .left)))
    (.pair (l.comp (projL (projL .left))) (projR (projL .left)))
    (prefix_r (b.comp (projL (projL .left))) .right)

theorem excess_check (a : R (tapeOracle B) m) (e : R (tapeOracle B) d)
    (l : R (tapeOracle B) f) (n : R (tapeOracle B) g) :
    Check (tapeOracle B) (fun i => excessive (m i).testBit (d i) (f i) (g i)) := by
  have c := (tiles_r (fun i => seen (m i).testBit (tag (exprAt (d i))) (f i) (g i)) n
    (finite_seen (a.comp .left) (FirstJump.Prescribed.expr_tag (e.comp .left))
      (l.comp .left) (n.comp .left) .right)).2
  exact Check.lt (twoPow n) (product c (twoPow (l.sum (.const 1))))

def Over (X : PartTape) (e : ℕ) := ∃ l n a, Named X a n ∧ excessive a.testBit e l n
def Hit (X Y : PartTape) (e l : ℕ) := ∃ n a b, Named X a n ∧ Named Y b n ∧
  seen a.testBit (tag (exprAt e)) l n b.testBit

theorem over_open (h : Given B F) : Opens B (fun r i => Over (F r) i) := by
  unfold Over
  apply op_ex
  apply op_ex
  apply op_ex
  exact (h.named .right (projR .left)).and (op_check
    (excess_check .right (projL (projL .left)) (projR (projL .left)) (projR .left)))

theorem hit_open (h : Given B F) (k : Given B H) :
    Opens B (fun r i => Hit (F r) (H r) i.unpair.1 i.unpair.2) := by
  unfold Hit
  apply op_ex
  apply op_ex
  apply op_ex
  exact (h.named (projR .left) (projR (projL .left))).and
    ((k.named .right (projR (projL .left))).and (op_check
      (finite_seen (projR .left) (FirstJump.Prescribed.expr_tag (projL (projL (projL .left))))
        (projR (projL (projL .left))) (projR (projL .left)) .right)))

theorem over_iff (x : Tape) (e : ℕ) :
    Over (data x) e ↔ ∃ l, fairTestBudget l <
      fairHaar (oracleEnumeratedLevel (denote (tapeNat x) (exprAt e)) l) := by
  simp only [Over,← finite_overspend]
  apply exists_congr
  intro l
  apply exists_congr
  intro n
  constructor
  · rintro ⟨a,h,k⟩
    unfold excessive
    rw [stage_local h]
    exact k
  intro t
  obtain ⟨a,_,p⟩ := bit_cover x n
  have h : Named (data x) a n := fun i b => congrArg Bool.toNat (p i b).symm
  exact ⟨a,h,by unfold excessive;rw [← stage_local h];exact t⟩

theorem hit_iff (x y : Tape) (e l : ℕ) :
    Hit (data x) (data y) e l ↔ y ∈ oracleEnumeratedLevel (denote (tapeNat x) (exprAt e)) l := by
  rw [← stages_exact,mem_iUnion]
  apply exists_congr
  intro n
  constructor
  · rintro ⟨a,b,g,t,k⟩
    rw [stage_local g,stage_mem]
    exact seen_reads le_rfl _ _ (fun i u => (tape_eq (t i u)).symm) k
  intro t
  obtain ⟨a,_,p⟩ := bit_cover x n
  obtain ⟨b,_,q⟩ := bit_cover y n
  have h : Named (data x) a n := fun i d => congrArg Bool.toNat (p i d).symm
  rw [stage_local h,stage_mem] at t
  exact ⟨a,b,h,fun i d => congrArg Bool.toNat (q i d).symm,
    seen_reads le_rfl _ _ (fun i u => (q i u).symm) t⟩

def Passes (X Y : PartTape) := ∀ e, Over X e ∨ ∃ l, ¬ Hit X Y e l
theorem passes_pi (h : Given B F) (k : Given B H) :
    PiThree B {r | Passes (F r) (H r)} :=
  ((over_open h).sigma.or
    (sigma_not (U:=fun r e l => Hit (F r) (H r) e l) (hit_open h k))).all

theorem passes_exact (x y : Tape) : Passes (data x) (data y) ↔ MartinLofRelative x y := by
  simp only [Passes,over_iff,hit_iff]
  constructor
  · intro h p g a
    obtain ⟨c,rfl⟩ := recursiveIn_denoted (tapeNat x) g
    have l := h (exprIndex c)
    rw [exprAt_index] at l
    exact l.resolve_left fun ⟨n,t⟩ => (a n).not_gt t
  intro h i
  apply or_iff_not_imp_left.mpr
  intro t
  exact h _ (denote_recursiveIn _ _) fun n => le_of_not_gt fun v => t ⟨n,v⟩

end CohenWords
