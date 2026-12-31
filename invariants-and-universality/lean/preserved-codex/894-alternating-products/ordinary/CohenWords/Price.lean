import CohenWords.Sections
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

open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode)
variable {a b c : ℕ → ℕ}

def Pays (l : Letter) (w n size : ℕ) :=
  match l with
  | C => 0 < size
  | L => 2^n < 2 * size * 2^w.unpair.1

theorem category_price (x : Tape) (i w n : ℕ) :
    Pays C w n (chunk Tst x i w n).card ↔ ∃ y, y ∈ (chunk Tst x i w n).carrier := by
  rw [Pays,Finset.card_pos]
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨a,t,rfl⟩ := Finset.mem_image.mp h
    exact ⟨_,(chunk_iff _ _ _ _ _).mpr (Finset.mem_filter.mp t).2⟩
  rintro ⟨y,t⟩
  obtain ⟨v,u,_⟩ := ClopenCode.carrier_mem.mp t
  exact ⟨v,u⟩

theorem measure_price (x : Tape) (i w n : ℕ) :
    Pays L w n (chunk Tst x i w n).card ↔
      fairHaar (win w) < 2 * fairHaar (chunk Tst x i w n).carrier := by
  rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness)]
  unfold Pays chunk
  rw [← measureReal_def,win_mass,ENNReal.toReal_mul,ENNReal.toReal_ofNat,← measureReal_def,
    tile_mass,← one_div,← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

theorem accepted_iff (l : Letter) (x : Tape) (i w : ℕ) (p : Shows Tst P) :
    Accepted l w (fun y => P (x ⊔ₜ y) i) ↔ ∃ n, Pays l w n (chunk Tst x i w n).card := by
  cases l with
  | C =>
    change (∃ y, y ∈ {y | Fits y w ∧ P (x ⊔ₜ y) i}) ↔ _
    rw [section_union x i w p]
    simp only [mem_iUnion,category_price]
    exact exists_comm
  | L =>
    rw [Accepted,section_union x i w p,(chunk_mono Tst x i w).directed_le.measure_iUnion,
      ENNReal.mul_iSup,lt_iSup_iff]
    exact exists_congr fun n => (measure_price _ _ _ _).symm

theorem price_check (l : Letter) (u : R (tapeOracle A) a) (v : R (tapeOracle A) b)
    (z : R (tapeOracle A) c) : Check (tapeOracle A) (fun i => Pays l (a i) (b i) (c i)) := by
  cases l with
  | C => exact Check.lt .zero z
  | L => exact Check.lt (twoPow v) (product (product (.const 2) z) (twoPow (projL u)))

theorem mask_join (u : R (tapeOracle A) a) (v : R (tapeOracle A) b)
    (z : R (tapeOracle A) c) :
    R (tapeOracle A) (fun i => tapeNat ((a i).testBit ⊔ₜ (b i).testBit) (c i)) := by
  have d : R (tapeOracle A) (fun i => c i / 2) := .comp (.divideConst (by decide)) z
  have t : R (tapeOracle A) (fun i => c i % 2) := .comp (.modConst (by decide)) z
  simp only [tapeNat,InvariantsUniversality.Chapter8.MissingMass.join,apply_ite Bool.toNat]
  exact .branchZero t (digit_r u d) (digit_r v d)

theorem mask_fits (u : R (tapeOracle A) a) (v : R (tapeOracle A) b)
    (z : R (tapeOracle A) c) :
    Check (tapeOracle A) (fun i => Fits ((a i).testBit ⊔ₜ (b i).testBit) (c i)) :=
  Check.all (F:=fun i j => tapeNat ((a i).testBit ⊔ₜ (b i).testBit) j =
    tapeNat (c i).unpair.2.testBit j) (projL z)
    (.eq (mask_join (u.comp .left) (v.comp .left) .right) (digit_r (projR (z.comp .left)) .right))

theorem seen_check (d : Check (tapeOracle A) (fun i => Tst i.unpair.1 i.unpair.2))
    (u : R (tapeOracle A) a) (v : R (tapeOracle A) b) (z : R (tapeOracle A) c)
    (k : R (tapeOracle A) f) (m : R (tapeOracle A) g) :
    Check (tapeOracle A) (fun j => SeenAt Tst (a j).testBit (b j) (c j) (f j) (g j).testBit) := by
  unfold SeenAt
  apply Check.and (Check.le (projL z) k)
  apply Check.and (fits_mask m z)
  apply Check.ex k
  apply Check.ex (k.comp .left)
  have h := d.reindex (.pair (.pair (v.comp (projL .left)) (projR .left)) .right)
  simp only [Nat.unpair_pair] at h
  exact h.and (mask_fits (u.comp (projL .left)) (m.comp (projL .left)) (projR .left))

theorem chunk_count (d : Check (tapeOracle A) (fun i => Tst i.unpair.1 i.unpair.2))
    (u : R (tapeOracle A) a) (v : R (tapeOracle A) b) (z : R (tapeOracle A) c)
    (k : R (tapeOracle A) f) :
    R (tapeOracle A) (fun j => (chunk Tst (a j).testBit (b j) (c j) (f j)).card) :=
  (tiles_r (fun j => SeenAt Tst (a j).testBit (b j) (c j) (f j)) k
    (seen_check d (u.comp .left) (v.comp .left) (z.comp .left) (k.comp .left) .right)).2

end CohenWords
