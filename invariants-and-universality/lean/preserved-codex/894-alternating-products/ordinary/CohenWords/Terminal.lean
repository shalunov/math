import CohenWords.Ordinary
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

/-- A valid peeling path gives the complete chronological list of cut degrees. -/
theorem rule_of_path {w : List Letter} {xs : List Tape} (n : xs.length = w.length)
    (p : Path (δ A) (δ (bank A xs)) (cuts A w xs)) :
    rule (δ A) (δ (bank A xs)) = (w.reverse,prefixes A xs.reverse) := by
  unfold rule
  rw [decode_eq p,List.map_reverse,letters A w xs n]
  exact Prod.ext rfl (cut_degrees A w xs n)

/-- The single rule works for every weak-three last real simultaneously,
for a full set of preceding tuples in any alternating experiment ending in L. -/
theorem decode_weak_terminal (A : Tape) (W : List Letter) (h : Alternates (W ++ [L])) :
    Experiment W (fun xs => ∀ t, WeakThree (finalTape A xs) t →
      rule (δ A) (δ (finalTape A xs ⊔ₜ t)) = (W ++ [L],prefixes A (xs ++ [t]))) := by
  unfold Experiment
  simp_rw [final_bank]
  unfold Alternates at h
  rw [List.reverse_append,List.reverse_singleton] at h
  generalize e : W.reverse = w at h ⊢
  have v : W = w.reverse := by simp [← e]
  rw [v]
  cases w with
  | nil =>
    intro t s
    exact rule_of_path (A:=A) (xs:=[t]) (w:=[L]) rfl
      (.more (fresh (.refl _) (ml_strict s.random))
        (fair_step (.refl _) s.random (.inl rfl)) .stop)
  | cons j w =>
    cases j with
    | L => exact (h.1 rfl).elim
    | C =>
      have p := parsed h.2 (clauses A (C::w))
      have n := sized (C::w)
      have u := (mixed_word_weak A w).mp (mixed A w)
      simp only [Full,Sample] at p n ⊢
      apply ((p.inter n).inter u).mono
      rintro xs ⟨⟨s,q⟩,z⟩
      apply ((s.and q).and (z.and (category_strict _))).mono
      rintro g ⟨⟨b,d⟩,k,a⟩ t l
      have y := k t l _ (.refl _) (fun v => a ((below_r _ _).trans v))
      have j := bank_above A (g::xs)
      have path : Path (δ A) (δ (bank A (t::g::xs))) (cuts A (L::C::w) (t::g::xs)) :=
        .more (fresh j (ml_strict l.random)) (fair_step j l.random (.inr y)) b.1
      have r := rule_of_path (xs:=t::g::xs) (w:=L::C::w) (congrArg Nat.succ d) path
      rw [List.reverse_cons,List.reverse_cons (a:=t)] at r
      exact r

end CohenWords
