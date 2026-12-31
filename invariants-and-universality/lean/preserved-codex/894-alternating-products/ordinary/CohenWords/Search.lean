import CohenWords.Price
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

def sectionTest (l : Letter) (P : Tape → ℕ → Prop) (x : Tape) (j : ℕ) :=
  Accepted l j.unpair.1 (fun y => P (x ⊔ₜ y) j.unpair.2)

theorem section_open (l : Letter) (p : Opens A P) : Opens A (sectionTest l P) := by
  obtain ⟨E,d,s⟩ := p.stages
  have h : Opens A (fun x j => ∃ n a, Named (data x) a n ∧
      Pays l j.unpair.1 n (chunk E a.testBit j.unpair.2 j.unpair.1 n).card) := by
    apply op_ex
    apply op_ex
    exact ((given_right A).named .right (projR .left)).and (op_check
      (price_check l (projL (projL .left)) (projR .left)
        (chunk_count d .right (projR (projL .left)) (projL (projL .left)) (projR .left))))
  apply h.congr
  intro x j
  rw [sectionTest,accepted_iff l _ _ _ s]
  apply exists_congr
  intro n
  constructor
  · rintro ⟨a,k,t⟩
    rw [chunk_eq (x':=a.testBit) (fun i u => tape_eq (k i u))]
    exact t
  intro t
  obtain ⟨a,_,g⟩ := bit_cover x n
  exact ⟨a,fun i u => congrArg Bool.toNat (g i u).symm,by rw [chunk_eq g];exact t⟩

/-- Process innermost sections first. Inputs are cylinders, one per
coordinate, followed by the index of a uniformly open event. -/
def scan : List Letter → (Tape → ℕ → Prop) → Tape → ℕ → Prop
  | [], P => P
  | l::w, P => scan w (sectionTest l P)

def pack : List Letter → ℕ → ℕ → ℕ
  | [], _, i => i
  | _::w, d, i => pack w d.unpair.2 (Nat.pair d.unpair.1 i)

theorem scan_open (p : Opens A P) (w : List Letter) : Opens A (scan w P) := by
  induction w generalizing P with
  | nil => exact p
  | cons l w ih => exact ih (section_open l p)

theorem pack_recursive (w : List Letter) (a : R (tapeOracle A) f) (b : R (tapeOracle A) g) :
    R (tapeOracle A) (fun j => pack w (f j) (g j)) := by
  induction w generalizing f g with
  | nil => exact b
  | cons l w ih => exact ih (projR a) (.pair (projL a) b)

theorem Opens.at_base (h : Opens A P) : Semi (tapeOracle A) (P A) := by
  obtain ⟨E,t,q⟩ := h
  apply Semi.congr _ fun i => (q A i).symm
  apply semi_ex
  have d := t.sub (.pair .left .right)
  exact (semi_check ((FirstJump.Prescribed.fits_tape (.refl A)).reindex .right)).and d

def Accepts (w : List Letter) (A : Tape) (P : Tape → ℕ → Prop) (d i : ℕ) :=
  scan w P A (pack w d i)

theorem accepts_semi (w : List Letter) (p : Opens A P) :
    Semi (tapeOracle A) (fun j => Accepts w A P j.unpair.1 j.unpair.2) :=
  (scan_open p w).at_base.sub (pack_recursive w .left .right)

def Rect : List Letter → ℕ → List Tape → Prop
  | [], _, xs => xs = []
  | _::_, _, [] => False
  | _::w, d, y::xs => Fits y d.unpair.1 ∧ Rect w d.unpair.2 xs

def LocalHigh : List Letter → ℕ → (List Tape → Prop) → Prop
  | [], _, q => q []
  | l::w, d, q => LocalHigh w d.unpair.2 (fun xs => High l d.unpair.1 (fun y => q (y::xs)))

/-- Nested acceptance is sufficient for an actual hit. In particular, the
open event can enumerate finite evidence from partial computations. -/
theorem scan_hits (p : Opens A P) (x : Tape) (w : List Letter) (d i : ℕ)
    {q : List Tape → Prop} (a : scan w P x (pack w d i)) (b : LocalHigh w d q) :
    ∃ xs, Rect w d xs ∧ P (bank x xs) i ∧ q xs := by
  induction w generalizing P d i q with
  | nil => exact ⟨[],rfl,a,b⟩
  | cons l w ih =>
    obtain ⟨xs,t,u,v⟩ := ih (section_open l p) d.unpair.2 (Nat.pair d.unpair.1 i)
      (q:=fun xs => High l d.unpair.1 (fun y => q (y::xs))) a b
    simp only [sectionTest,Nat.unpair_pair] at u
    have o : IsOpen {y | P (bank x xs ⊔ₜ y) i} :=
      (p.topology i).preimage (join_continuous.comp (continuous_const.prodMk continuous_id))
    obtain ⟨y,s,e,k⟩ := hit_high u v o
    exact ⟨y::xs,⟨s,t⟩,e,k⟩

theorem accepts_hits (p : Opens A P) (w : List Letter) (d i : ℕ)
    {q : List Tape → Prop} (a : Accepts w A P d i) (b : LocalHigh w d q) :
    ∃ xs, Rect w d xs ∧ P (bank A xs) i ∧ q xs := scan_hits p _ _ _ _ a b

end CohenWords
