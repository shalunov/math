import CohenWords.Output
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

def badC (A : Tape) (e f : ℕ) (x : Tape) :=
  checkOutput e x ∧ checkOutput f x ∧
    MartinLofRelative (A ⊔ₜ out e x) (out f x) ∧ ¬ out e x ⊔ₜ out f x ≤ₜ priorTape x

def badL (A : Tape) (r e f a : ℕ) (x : Tape) :=
  checkOutput e x ∧ checkOutput f x ∧ checkOutput a (priorTape x) ∧
    ¬ out a (priorTape x) ≤ₜ priorTape (priorTape x) ∧
    MartinLofRelative (A ⊔ₜ out e x) (out f x) ∧
    run r (data (A ⊔ₜ out e x ⊔ₜ out f x)) = data (out a (priorTape x)) ∧
    ¬ out a (priorTape x) ≤ₜ A ⊔ₜ out e x

theorem badC_meas (A : Tape) (e f : ℕ) : MeasurableSet {x | badC A e f x} :=
  (check_meas e).inter ((check_meas f).inter
    ((ml_meas (join_meas measurable_const (out_meas e)) (out_meas f)).inter
      (le_meas (join_meas (out_meas e) (out_meas f)) prior_meas).compl))

theorem badL_meas (A : Tape) (r e f a : ℕ) : MeasurableSet {x | badL A r e f a x} := by
  have t := (out_meas a).comp prior_meas
  have v := join_meas (measurable_const (a:=A)) (out_meas e)
  exact (check_meas e).inter ((check_meas f).inter (((check_meas a).preimage prior_meas).inter
    ((le_meas t (prior_meas.comp prior_meas)).compl.inter
      ((ml_meas v (out_meas f)).inter ((computes_meas r (join_meas v (out_meas f)) t).inter
        (le_meas t v).compl)))))

theorem badC_exact (A : Tape) (e f : ℕ) (g : Tape) (xs : List Tape) :
    CatFailure A e f (g::xs) ↔ badC A e f (bank A (g::xs)) := by
  simp only [CatFailure,badC,bank,List.tail_cons,prior_join]
  constructor
  · rintro ⟨v,s,h,u,m,t⟩
    unfold checkOutput
    rw [out_eq h,out_eq u]
    exact ⟨h,u,m,t⟩
  rintro ⟨h,u,m,t⟩
  exact ⟨_,_,h,u,m,t⟩

theorem badL_exact (A : Tape) (r e f a : ℕ) (g y : Tape) (xs : List Tape) :
    MixFailure A r e f a (y::g::xs) ↔ badL A r e f a (bank A (y::g::xs)) := by
  simp only [MixFailure,badL,bank,List.tail_cons,prior_join]
  constructor
  · rintro ⟨v,s,z,h,u,p,q,l,m,t⟩
    unfold checkOutput
    rw [out_eq h,out_eq u,out_eq p]
    exact ⟨h,u,p,q,l,m,t⟩
  rintro ⟨h,u,p,q,l,m,t⟩
  exact ⟨_,_,_,h,u,p,q,l,m,t⟩

theorem avoided_outside {l : Letter} {A : Tape} {r e f n : ℕ} {J : ℕ → ℕ → Prop}
    {xs : List Tape} (h : Avoid l A r e f J n xs) : outside l A r e f J n (bank A xs) := by
  obtain ⟨v,s,p,q,t⟩ := h
  exact fun d j k u => t d j k ((forward_exact _ _ _ _ p q).mp u)

end CohenWords
