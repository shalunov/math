import CohenWords.Average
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

def factor : List Letter → ℝ
  | [] => 1
  | C::w => factor w
  | L::w => factor w * 3

theorem factor_pos (W : List Letter) : 0 < factor W := by
  induction W with
  | nil => exact zero_lt_one
  | cons i _ h => cases i with
    | C => exact h
    | L => exact mul_pos h (by norm_num)

variable {J : ℕ → Type} [∀ k, Fintype (J k)] {bnd : ℝ} {q : List Tape → Prop}

/-- Ordered backward averaging. The finite lottery can change with depth.
No exchange of two quantifiers on the actual word is involved. -/
theorem backward (W : List Letter) (d : ℕ) (hi : LocalHigh W d q)
    (p : Opens A P) (rates : ∀ k, J k → ℝ) (t : ∀ k i, 0 ≤ rates k i)
    (c : 0 ≤ bnd) (keys : ∀ k, J k → ℕ)
    (a : ∀ xs, Rect W d xs → q xs →
      ∀ᶠ k in atTop, risk (rates k) (fun i => ¬ P (bank A xs) (keys k i)) ≤ bnd) :
    ∀ᶠ k in atTop, risk (rates k) (fun i => ¬ Accepts W A P d (keys k i)) ≤ factor W * bnd := by
  induction W generalizing P q d bnd keys with
  | nil =>
    rw [factor,one_mul]
    exact a [] rfl hi
  | cons l W ih =>
    let next (k : ℕ) (i : J k) := Nat.pair d.unpair.1 (keys k i)
    have h : LocalHigh W d.unpair.2 (fun xs => High l d.unpair.1 (fun y => q (y::xs))) := hi
    cases l with
    | C =>
      apply ih _ h (section_open C p) c next
      intro xs rect y
      obtain ⟨z,r⟩ := hit_high (p:=fun _ => True) (l:=C)
        ⟨_,fits_self _,trivial⟩ y (by simp)
      apply (a (z::xs) ⟨r.1,rect⟩ r.2.2).mono
      intro k g
      apply le_trans _ g
      apply risk_mono (t k)
      intro i v b
      apply v
      simp only [sectionTest,next,Nat.unpair_pair,Accepted]
      exact ⟨z,r.1,b⟩
    | L =>
      rw [factor,mul_assoc]
      apply ih _ h (section_open L p) (mul_nonneg (by norm_num) c) next
      intro xs rect y
      have g := average_measure y
        (fun k i z => P (bank A xs ⊔ₜ z) (keys k i))
        (fun k i => (p.topology _).preimage (join_continuous.comp
          (continuous_const.prodMk continuous_id))) rates t c
        (fun z b s => a (z::xs) ⟨b,rect⟩ s)
      simp only [next,sectionTest,Nat.unpair_pair]
      exact g

theorem wins (W : List Letter) (d : ℕ) (hi : LocalHigh W d q)
    (p : Opens A P) (rates : ∀ k, J k → ℝ) (t : ∀ k i, 0 ≤ rates k i)
    (z : ∀ k, ∑ i, rates k i = 1)
    (c : 0 ≤ bnd) (m : factor W * bnd < 1) (keys : ∀ k, J k → ℕ)
    (a : ∀ xs, Rect W d xs → q xs →
      ∀ᶠ k in atTop, risk (rates k) (fun i => ¬ P (bank A xs) (keys k i)) ≤ bnd) :
    ∃ k i, Accepts W A P d (keys k i) := by
  obtain ⟨k,h⟩ := (backward W d hi p rates t c keys a).exists
  by_contra! e
  have u : risk (rates k) (fun i => ¬ Accepts W A P d (keys k i)) = 1 := by
    unfold risk
    simp only [e,not_false_eq_true,ite_true,z]
  exact m.not_ge (u ▸ h)

end CohenWords
