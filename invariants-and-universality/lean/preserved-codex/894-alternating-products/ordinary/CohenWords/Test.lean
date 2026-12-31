import CohenWords.Commit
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

variable {J : ℕ → ℕ → Prop} {W : List Letter}

def Row (J : ℕ → ℕ → Prop) (Q : Tape → ℕ → Prop) (s : Tape) (n d : ℕ) :=
  ∃ j, J (Nat.pair n d) j ∧ Q s (key n d j)
def Level (J : ℕ → ℕ → Prop) (Q : Tape → ℕ → Prop) (s : Tape) (n : ℕ) :=
  ∃ d, Row J Q s n d

def credit (k : ℕ) := fairTestBudget (k.unpair.1.unpair.2 + k.unpair.1.unpair.1 + 1)
def Cheap (Q : Tape → ℕ → Prop) := ∀ k, fairHaar {s | Q s k} ≤ credit k

theorem credit_key (n d j : ℕ) : credit (key n d j) = fairTestBudget (d+n+1) := by
  simp only [credit,key,Nat.unpair_pair]

theorem level_open (t : Selected W A P J) (l : A ≤ₜ B) (p : Opens B Q) :
    Opens B (Level J Q) := by
  obtain ⟨E,k,e⟩ := t.1
  have s : Semi (tapeOracle B) (fun i => J i.unpair.1 i.unpair.2) :=
    ⟨E,recursive_oracle_mono l k,e⟩
  unfold Level Row
  apply op_ex
  apply op_ex
  have y := (op_semi s).and p
  simp only [key,Nat.pair_unpair]
  exact y

theorem row_mass (t : Selected W A P J) (p : Cheap Q) (n d : ℕ) :
    fairHaar {s | Row J Q s n d} ≤ fairTestBudget (d+n+1) := by
  by_cases g : ∃ j, J (Nat.pair n d) j
  · obtain ⟨j,h⟩ := g
    have e : {s | Row J Q s n d} ⊆ {s | Q s (key n d j)} := by
      rintro s ⟨k,w,v⟩
      rwa [t.2.2.1 _ _ _ w h] at v
    exact (measure_mono e).trans ((p _).trans_eq (credit_key _ _ _))
  rw [show {s | Row J Q s n d} = ∅ from Set.eq_empty_of_forall_notMem
    (fun _ ⟨j,u,_⟩ => g ⟨j,u⟩),measure_empty]
  exact bot_le

theorem level_mass (t : Selected W A P J) (p : Cheap Q) (n : ℕ) :
    fairHaar {s | Level J Q s n} ≤ fairTestBudget n := by
  rw [show {s | Level J Q s n} = ⋃ d, {s | Row J Q s n d} from by ext; simp [Level]]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (row_mass t p n)).trans_eq ?_)
  unfold fairTestBudget
  simp_rw [Nat.add_assoc,pow_add _ _ (n+(1+1))]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two,
    show n+(1+1)=n+1+1 by omega,pow_succ',← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

/-- The table commitment is made in A. The final relative oracle need only
compute A. In particular it never has to compute the earlier tuple. -/
theorem avoids_level (t : Selected W A P J) (l : A ≤ₜ B) (p : Opens B Q)
    (c : Cheap Q) (h : MartinLofRelative B S) :
    ∃ n, ∀ d j, J (Nat.pair n d) j → ¬ Q S (key n d j) := by
  obtain ⟨n,e⟩ := (level_open t l p).avoids (level_mass t c) h
  exact ⟨n,fun d j g a => e ⟨d,j,g,a⟩⟩

/-- On a rectangle with high avoidance, every table search fails. This
statement includes every possible divergence of the forward program. -/
theorem failed_search (t : Selected W A P J) (p : Opens A P) (n d : ℕ)
    {q : List Tape → Prop} (h : LocalHigh W d q)
    (v : ∀ xs, Rect W d xs → q xs → ∀ j, J (Nat.pair n d) j → ¬ P (bank A xs) (key n d j)) :
    ¬ ∃ j, Accepts W A P d (key n d j) := by
  intro y
  obtain ⟨j,b⟩ := t.2.2.2 n d y
  obtain ⟨xs,u,k,r⟩ := accepts_hits p W d _ (t.2.1 n d j b) h
  exact v xs u r j b k

end CohenWords
