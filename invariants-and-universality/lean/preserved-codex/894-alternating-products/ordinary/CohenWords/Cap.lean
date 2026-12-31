import CohenWords.Deadline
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

variable {l : Letter}
def depth (j : ℕ) := j.unpair.1.unpair.2 + j.unpair.1.unpair.1 + 2
def bill (l : Letter) (r j n : ℕ) (x : Tape) := tiles n (Trial l r j n x)
def Permit (l : Letter) (r j n : ℕ) (x : Tape) :=
  match l with
  | C => (bill C r j n x).card * 2^depth j ≤ 2^n
  | L => (bill L r j n x).card * 2^depth j < 2^n
def TestHit (l : Letter) (r : ℕ) (x y : Tape) (j : ℕ) :=
  ∃ n, Permit l r j n x ∧ Trial l r j n x y

theorem bill_eq (l : Letter) (r j n : ℕ) (x : Tape) :
    (bill l r j n x).carrier = {y | Trial l r j n x y} := by
  ext
  exact tiles_mem (fun _ _ e => trial_local (fun _ _ => rfl) e) _

theorem credit_real (j : ℕ) : (credit j).toReal = 1 / (2:ℝ)^depth j := by
  unfold credit fairTestBudget depth
  rw [ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,inv_pow,one_div]

theorem permit_C (r j n : ℕ) (x : Tape) : Permit C r j n x ↔
    fairHaar {y | Trial C r j n x y} ≤ credit j := by
  rw [← bill_eq,← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (by unfold credit fairTestBudget;finiteness),credit_real,← measureReal_def]
  unfold Permit bill
  rw [tile_mass,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

theorem permit_L (r j n : ℕ) (x : Tape) : Permit L r j n x ↔
    fairHaar {y | Trial L r j n x y} < credit j := by
  rw [← bill_eq,← ENNReal.toReal_lt_toReal (measure_ne_top _ _)
    (by unfold credit fairTestBudget;finiteness),credit_real,← measureReal_def]
  unfold Permit bill
  rw [tile_mass,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

theorem permit_local (u : ∀ i < n, X i = Y i) : Permit l r j n X ↔ Permit l r j n Y := by
  have e : bill l r j n X = bill l r j n Y :=
    congrArg (tiles n) (funext fun y => propext
      ⟨trial_local u (fun _ _ => rfl),trial_local (fun i h => (u i h).symm) (fun _ _ => rfl)⟩)
  cases l <;> simp only [Permit,e]

theorem count_check (l : Letter) (r : ℕ) (u : R (tapeOracle A) a)
    (v : R (tapeOracle A) b) (p : R (tapeOracle A) c) :
    R (tapeOracle A) (fun i => (bill l r (a i) (b i) (c i).testBit).card) :=
  (tiles_r (fun i => Trial l r (a i) (b i) (c i).testBit) v
    (trial_check l r (u.comp .left) (v.comp .left) (p.comp .left) .right)).2

theorem permit_check (l : Letter) (r : ℕ) (u : R (tapeOracle A) a)
    (v : R (tapeOracle A) b) (p : R (tapeOracle A) c) :
    Check (tapeOracle A) (fun i => Permit l r (a i) (b i) (c i).testBit) := by
  have d := product (count_check l r u v p)
    (twoPow (((projR (projL u)).sum (projL (projL u))).sum (.const 2)))
  cases l with
  | C => exact Check.le d (twoPow v)
  | L => exact Check.lt d (twoPow v)

theorem cheap_hit (l : Letter) (r : ℕ) (x : Tape) : Cheap (TestHit l r x) := by
  intro j
  let E (n : ℕ) := {y | Permit l r j n x ∧ Trial l r j n x y}
  have g : Directed (· ⊆ ·) E := by
    intro m n
    by_cases h : Permit l r j m x
    · by_cases p : Permit l r j n x
      · rcases le_total m n with k|k
        · exact ⟨n,fun _ v => ⟨p,trial_later k v.2⟩,Subset.rfl⟩
        exact ⟨m,Subset.rfl,fun _ v => ⟨h,trial_later k v.2⟩⟩
      exact ⟨m,Subset.rfl,fun _ v => (p v.1).elim⟩
    exact ⟨n,fun _ v => (h v.1).elim,Subset.rfl⟩
  rw [show {s | TestHit l r x s j} = ⋃ n, E n by ext; simp only [TestHit,E,mem_iUnion,mem_ofPred_eq],
    g.measure_iUnion]
  apply iSup_le
  intro n
  by_cases p : Permit l r j n x
  · refine (measure_mono (show E n ⊆ {y | Trial l r j n x y} from fun _ h => h.2)).trans ?_
    cases l with
    | C => exact (permit_C _ _ _ _).mp p
    | L => exact ((permit_L _ _ _ _).mp p).le
  simp only [E,p,false_and,Set.ofPred_false,measure_empty]
  exact bot_le

theorem category_hit (r j : ℕ) (x y : Tape) :
    TestHit C r x y j ↔ tagPair j x y ∧ fairHaar {s | tagPair j x s} ≤ credit j := by
  constructor
  · rintro ⟨n,p,u⟩
    obtain ⟨k,b⟩ := u
    exact ⟨b,by simpa only [Trial,k,true_and] using (permit_C _ _ _ _).mp p⟩
  rintro ⟨u,b⟩
  exact ⟨lock j,(permit_C _ _ _ _).mpr (by simpa only [Trial,le_refl,true_and]),le_rfl,u⟩

end CohenWords
