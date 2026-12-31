import CohenWords.Full
import CohenWords.Pair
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

/-- Chronological interface to the ordered experiment. -/
def Experiment (W : List Letter) (p : List Tape → Prop) :=
  Full W.reverse (fun xs => p xs.reverse)
def finalTape (A : Tape) (xs : List Tape) := xs.foldl (fun x y => x ⊔ₜ y) A
def deg (x : Tape) : D := δ x
def prefixes (A : Tape) (xs : List Tape) : List D :=
  (xs.scanl (fun x y => x ⊔ₜ y) A).map deg
def Alternates (W : List Letter) := alternating W.reverse

theorem final_bank (A : Tape) (xs : List Tape) : finalTape A xs.reverse = bank A xs := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    rw [List.reverse_cons,finalTape,List.foldl_append,List.foldl_cons,List.foldl_nil,bank]
    unfold finalTape at ih
    rw [ih]

theorem cut_degrees (A : Tape) (W : List Letter) (xs : List Tape) (h : xs.length = W.length) :
    (cuts A W xs).reverse.map Prod.snd ++ [deg (bank A xs)] = prefixes A xs.reverse := by
  induction W generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons => simp at h
  | cons i W ih =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      have r := ih ys (Nat.succ.inj h)
      have k := final_bank A ys
      unfold finalTape at k
      rw [cuts,List.reverse_cons,List.map_append]
      change ((cuts A W ys).reverse.map Prod.snd ++ [deg (bank A ys)]) ++ [deg (bank A (y::ys))] = _
      rw [r]
      unfold prefixes
      rw [List.reverse_cons,List.scanl_append,List.map_append,k]
      rfl

theorem clauses (A : Tape) (W : List Letter) : LocalClauses A W := by
  induction W with
  | nil => trivial
  | cons l W ih =>
    cases l with
    | C => exact ⟨category A W,ih⟩
    | L =>
      cases W with
      | nil => trivial
      | cons _ W => exact ⟨mixed A W,ih⟩

/-- Theorem 3.1 in the ambient (ordinary) interpretation. The earlier
tuple is in the forward oracle and is absent from the randomness oracle. -/
theorem theorem_3_1 (A : Tape) (W : List Letter) :
    Experiment W (fun xs => ∀ᶠ g in residual Tape,
      ∀ v s, v ≤ₜ finalTape A xs ⊔ₜ g → s ≤ₜ finalTape A xs ⊔ₜ g →
        MartinLofRelative (A ⊔ₜ v) s → v ⊔ₜ s ≤ₜ finalTape A xs) ∧
    Experiment W (fun xs => ∀ᶠ g in residual Tape, ∀ᵐ y ∂fairHaar,
      ∀ z, z ≤ₜ finalTape A xs ⊔ₜ g → ¬ z ≤ₜ finalTape A xs →
      ∀ v s, v ≤ₜ finalTape A xs ⊔ₜ g ⊔ₜ y → s ≤ₜ finalTape A xs ⊔ₜ g ⊔ₜ y →
        MartinLofRelative (A ⊔ₜ v) s → z ≤ₜ A ⊔ₜ v ⊔ₜ s → z ≤ₜ A ⊔ₜ v) := by
  unfold Experiment
  simp_rw [final_bank]
  exact ⟨category A _,mixed A _⟩

/-- The decoding rule sees just the cutoff degree and the endpoint degree. -/
def rule (a x : D) : List Letter × List D :=
  ((decode a x).map Prod.fst,(decode a x).map Prod.snd ++ [x])

theorem corollary_3_2 (A : Tape) (W : List Letter) (h : Alternates W) :
    Experiment W (fun xs =>
      rule (δ A) (δ (finalTape A xs)) = (W,prefixes A xs)) := by
  apply ((sized W.reverse).inter (decode_full A W.reverse h (clauses _ _))).mono
  rintro xs ⟨s,a,b⟩
  unfold rule
  rw [final_bank,b,List.reverse_reverse,a]
  exact Prod.ext rfl (cut_degrees A W.reverse xs s)

theorem single_rule (a : D) :
    ∃ f : D → List Letter × List D, ∀ A : Tape, δ A = a →
      ∀ W, Alternates W → Experiment W (fun xs =>
        f (δ (finalTape A xs)) = (W,prefixes A xs)) :=
  ⟨rule a,fun A e => e ▸ corollary_3_2 A⟩

/-- Lemma 3.3 for arbitrary earlier words, simultaneously for every real
avoiding all null effective Pi-three sets over the actual preceding oracle. -/
theorem lemma_3_3 (A : Tape) (W : List Letter) :
    Experiment W (fun xs => ∀ᶠ g in residual Tape, ∀ y,
      WeakThree (finalTape A xs ⊔ₜ g) y →
      ∀ z, z ≤ₜ finalTape A xs ⊔ₜ g → ¬ z ≤ₜ finalTape A xs →
      ∀ v s, v ≤ₜ finalTape A xs ⊔ₜ g ⊔ₜ y → s ≤ₜ finalTape A xs ⊔ₜ g ⊔ₜ y →
        MartinLofRelative (A ⊔ₜ v) s → z ≤ₜ A ⊔ₜ v ⊔ₜ s → z ≤ₜ A ⊔ₜ v) := by
  unfold Experiment
  simp_rw [final_bank]
  exact (mixed_word_weak _ _).mp (mixed _ _)

end CohenWords
