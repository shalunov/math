import HiddenLC.Dense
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
namespace HiddenLC
open CohenWords
open FirstJump.Prescribed (OneGeneric)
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


def paint (j x : ℕ) : Tape := fun i => (bins j).testBit (Nat.pair (cell (lock j) x.testBit) i)
def MatchRow (F H : PartTape) (j : ℕ) :=
  ∃ x, Named F x (lock j) ∧ Prefix H (depth j) (paint j x)
def Good (e : ℕ) (B : Tape) (j : ℕ) :=
  ∀ a : ℕ, a < 2^depth j → ∃ g, Fits g j.unpair.1.unpair.2.unpair.2 ∧
    MatchRow (program B e g) (data a.testBit) j

theorem lockR (h : R (tapeOracle A) f) : R (tapeOracle A) (fun i => lock (f i)) := projL (projR h)
theorem depthR (h : R (tapeOracle A) f) : R (tapeOracle A) (fun i => depth (f i)) :=
  ((projR (projL h)).sum (projL (projL h))).sum (.const 2)

theorem row_open {F H : Tape → PartTape} (a : Given A F) (b : Given A H)
    (q : R (tapeOracle A) f) :
    Opens A (fun x i => MatchRow (F x) (H x) (f i)) := by
  unfold MatchRow
  apply op_ex
  refine (a.named .right (lockR (q.comp .left))).and ?_
  apply op_all (U:=fun x i t => H x t (tapeNat (paint (f i.unpair.1) i.unpair.2) t))
    (depthR (q.comp .left))
  have z := q.comp (projL .left)
  exact b.read .right (digit_r (projR (projR z)) (.pair (prefix_r (projR .left) (lockR z)) .right))

theorem good_open (e : ℕ) : Opens A (Good e) := by
  have s : Opens A (fun y (i : ℕ) => MatchRow (run e (data y)) (data i.unpair.2.testBit) i.unpair.1) := by
    unfold MatchRow
    apply op_ex
    refine (((given_right A).fixed e).named .right (lockR (projL .left))).and ?_
    apply op_check
    apply Check.all (F:=fun i t => tapeNat i.unpair.1.unpair.2.testBit t =
      tapeNat (paint i.unpair.1.unpair.1 i.unpair.2) t) (depthR (projL .left))
    have z : R (tapeOracle A) (fun i => i.unpair.1.unpair.1.unpair.1) := projL (projL .left)
    exact Check.eq (digit_r (projR (projL .left)) .right)
      (digit_r (projR (projR z)) (.pair (prefix_r (projR .left) (lockR z)) .right))
  apply op_all (U:=fun B j a => ∃ g, Fits g j.unpair.1.unpair.2.unpair.2 ∧
    MatchRow (program B e g) (data a.testBit) j) (twoPow (depthR .id))
  have t := (section_open C s).sub (.pair (projR (projR (projL .left))) .id)
  simpa only [sectionTest,Nat.unpair_pair,Accepted,program] using t

theorem row_cheap (V : Tape) : Cheap (fun s => MatchRow (data V) (data s)) := by
  intro j
  obtain ⟨x,_,b⟩ := bit_cover V (lock j)
  have h : {s | MatchRow (data V) (data s) j} ⊆
      {s | addr (depth j) s = addr (depth j) (paint j x)} := by
    rintro s ⟨y,p,u⟩
    have t : cell (lock j) y.testBit = cell (lock j) x.testBit :=
      congrArg encode (prefix_eq (fun i h => (tape_eq (p i h)).symm.trans (b i h).symm))
    apply (addr_eq _ _ _).mpr
    intro i a
    have m := tape_eq (u i a)
    unfold paint at m ⊢
    rwa [t] at m
  refine (measure_mono h).trans ?_
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (by unfold credit fairTestBudget;finiteness),credit_real,← measureReal_def,bin_mass,one_div]

theorem painter {k m : ℕ} (H : Bin k → Bin m) :
    ∃ j, ∀ n d, lock (key n d j) = k ∧
      ∀ x : ℕ, addr m (paint (key n d j) x) = H (addr k x.testBit) := by
  choose t _ a using fun i : Bin k => Finset.mem_image.mp (H i).property
  let J := Finset.univ.biUnion fun b : Bin k =>
    ((Finset.range m).filter (fun i => (t b).testBit i = true)).image (Nat.pair b.val)
  obtain ⟨r,h⟩ := finite_mask J
  refine ⟨Nat.pair k r,fun n d => ⟨by simp [lock,key],fun x => ?_⟩⟩
  let v := addr k x.testBit
  refine Eq.trans ((addr_eq _ (t v).testBit _).mpr ?_) (Subtype.ext (a v))
  intro i l
  apply Bool.eq_iff_iff.mpr
  simp only [paint,bins,key,lock,Nat.unpair_pair]
  change Nat.pair v.val i ∈ mask r ↔ _
  rw [h,Finset.mem_coe]
  constructor
  · intro p
    obtain ⟨z,_,y⟩ := Finset.mem_biUnion.mp p
    obtain ⟨j,w,q⟩ := Finset.mem_image.mp y
    obtain ⟨b,rfl⟩ := Nat.pair_eq_pair.mp q
    rw [← (Subtype.ext b : z = v)]
    exact (Finset.mem_filter.mp w).2
  exact fun g => Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,
    Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,g⟩,rfl⟩⟩

end HiddenLC
