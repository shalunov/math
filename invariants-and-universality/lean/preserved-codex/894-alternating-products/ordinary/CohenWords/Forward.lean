import CohenWords.Cap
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

def observed (l : Letter) (r : ℕ) (F H : PartTape) (j : ℕ) :=
  ∃ n a b, Named F a n ∧ Named H b n ∧ Permit l r j n a.testBit ∧ Trial l r j n a.testBit b.testBit

theorem observed_open {F H : Tape → PartTape} (l : Letter) (r : ℕ)
    (p : Given A F) (s : Given A H) : Opens A (fun x => observed l r (F x) (H x)) := by
  unfold observed
  apply op_ex
  apply op_ex
  apply op_ex
  exact (p.named (projR .left) (projR (projL .left))).and
    ((s.named .right (projR (projL .left))).and
      ((op_check (permit_check l r (projL (projL .left)) (projR (projL .left)) (projR .left))).and
        (op_check (trial_check l r (projL (projL .left)) (projR (projL .left)) (projR .left) .right))))

theorem observed_exact (l : Letter) (r j : ℕ) (x y : Tape) :
    observed l r (data x) (data y) j ↔ TestHit l r x y j := by
  constructor
  · rintro ⟨n,a,b,h,k,u,p⟩
    have f (i) (v : i < n) := (tape_eq (h i v)).symm
    have g (i) (v : i < n) := (tape_eq (k i v)).symm
    exact ⟨n,(permit_local f).mp u,trial_local f g p⟩
  rintro ⟨n,u,p⟩
  obtain ⟨a,_,f⟩ := bit_cover x n
  obtain ⟨b,_,g⟩ := bit_cover y n
  exact ⟨n,a,b,fun i v => congrArg Bool.toNat (f i v).symm,
    fun i v => congrArg Bool.toNat (g i v).symm,(permit_local f).mpr u,
    trial_local (fun i v => (f i v).symm) (fun i v => (g i v).symm) p⟩

theorem testhit_open (l : Letter) (r : ℕ) (h : X ≤ₜ B) : Opens B (TestHit l r X) :=
  (observed_open l r (given_left h) (given_right B)).congr (fun _ _ => observed_exact _ _ _ _ _)

def Input (l : Letter) (A V : Tape) :=
  match l with
  | C => V
  | L => A ⊔ₜ V

def firstTape (l : Letter) (A : Tape) (F : PartTape) :=
  match l with
  | C => F
  | L => merged (data A) F

def forward (l : Letter) (A : Tape) (r e f : ℕ) (x : Tape) :=
  observed l r (firstTape l A (run e (data x))) (run f (data x))

theorem forward_open (l : Letter) (A : Tape) (r e f : ℕ) :
    Opens A (forward l A r e f) := by
  have h := given_right A
  apply observed_open l r _ (h.fixed f)
  cases l with
  | C => exact h.fixed e
  | L => exact (given_left (.refl A)).merge (h.fixed e)

theorem forward_exact (l : Letter) (A : Tape) (r j : ℕ) {e f : ℕ}
    (u : run e (data X) = data V) (v : run f (data X) = data S) :
    forward l A r e f X j ↔ TestHit l r (Input l A V) S j := by
  unfold forward
  rw [u,v]
  cases l <;> simp only [Input,firstTape,merge_data,observed_exact]

def Law (r j : ℕ) (x : Tape) := {s | ∃ n, Trial L r j n x s}
def WritesPrefix (r k : ℕ) (x y z : Tape) :=
  ∀ i < k, run r (data (x ⊔ₜ y)) i (tapeNat z i)

theorem law_iff (r j : ℕ) (x y : Tape) :
    y ∈ Law r j x ↔ ∃ z : Tape, tagWord j z ∧ WritesPrefix r (lock j) x y z := by
  constructor
  · rintro ⟨n,z,_,g,p⟩
    exact ⟨_,g,(writes_ever _ _ _ _ _).mp ⟨n,p⟩⟩
  rintro ⟨z,g,p⟩
  obtain ⟨a,h,t⟩ := bit_cover z (lock j)
  have b : tagWord j a.testBit := by
    unfold tagWord cell
    rw [prefix_eq t]
    exact g
  obtain ⟨n,c⟩ := (writes_ever r (lock j) a x y).mpr
    (fun i l => by rw [show tapeNat a.testBit i = tapeNat z i from congrArg Bool.toNat (t i l)]
                   exact p i l)
  exact ⟨n,a,h,b,c⟩

theorem reverse_hit {x y z : Tape} (d : run r (data (x ⊔ₜ y)) = data z)
    (h : tagWord j z) (p : fairHaar (Law r j x) < credit j) :
    TestHit L r x y j := by
  obtain ⟨n,b⟩ := (law_iff r j x y).mpr ⟨z,h,fun i _ => (computes_iff _ _ _).mp d i⟩
  have t : {s | Trial L r j n x s} ⊆ Law r j x := fun _ u => ⟨n,u⟩
  exact ⟨n,(permit_L _ _ _ _).mpr ((measure_mono t).trans_lt p),b⟩

end CohenWords
