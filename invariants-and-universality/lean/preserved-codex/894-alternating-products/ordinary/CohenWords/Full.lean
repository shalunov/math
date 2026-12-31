import CohenWords.Local
import CohenWords.Failure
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

theorem cat_fixed (A : Tape) (W : List Letter) (e f : ℕ) :
    Full (C::W) (fun xs => ¬ CatFailure A e f xs) := by
  obtain ⟨J,t,b,_⟩ := witness_levels C A 0 e f (C::W)
  let E (xs : List Tape) (n : ℕ) := CatFailure A e f xs ∧ outside C A 0 e f J n (bank A xs)
  have q (n : ℕ) : Regular A (C::W) (fun xs => E xs n) := by
    refine ⟨_,(badC_meas A e f).inter (outside_meas C A 0 e f J n),?_⟩
    rintro (_|⟨g,xs⟩) u
    · simp at u
    exact and_congr_left' (badC_exact _ _ _ _ _)
  have h (n d : ℕ) : ¬ LocalHigh (C::W) d (fun xs => E xs n) := by
    intro l
    have y := failed_search t (forward_open _ _ _ _ _) n d l
      (fun _ _ g => g.2 d)
    apply y
    apply category_search A W e f n d _ l
    rintro xs _ g _ ⟨⟨v,z,u,p,_,k⟩,_⟩
    exact ⟨v,z,u,p,k⟩
  apply (Full.all (p:=fun xs i => ¬ E xs i) (fun i => localized (q i) (h i))).mono
  intro xs u g
  obtain ⟨v,z,p,m,r,_⟩ := g
  obtain ⟨n,w⟩ := b xs v z p m r
  exact u n ⟨⟨v,z,p,m,r,by assumption⟩,avoided_outside w⟩

theorem mix_fixed (A : Tape) (W : List Letter) (r e f a : ℕ) :
    Full (L::C::W) (fun xs => ¬ MixFailure A r e f a xs) := by
  obtain ⟨J,t,b,_⟩ := witness_levels L A r e f (L::C::W)
  let E (xs : List Tape) (n : ℕ) := MixFailure A r e f a xs ∧ outside L A r e f J n (bank A xs)
  have q (n : ℕ) : Regular A (L::C::W) (fun xs => E xs n) := by
    refine ⟨_,(badL_meas A r e f a).inter (outside_meas L A r e f J n),?_⟩
    rintro (_|⟨y,_|⟨g,xs⟩⟩) u
    · simp at u
    · simp at u
    exact and_congr_left' (badL_exact _ _ _ _ _ _ _ _)
  have h (n d : ℕ) : ¬ LocalHigh (L::C::W) d (fun xs => E xs n) := by
    intro l
    have y := failed_search t (forward_open _ _ _ _ _) n d l
      (fun _ _ g => g.2 d)
    apply y
    apply mixed_search A W r e f a n d _ l
    rintro xs _ g y _ _ ⟨⟨v,s,z,u,p,j,k,_,d,m⟩,_⟩
    exact ⟨z,j,k,v,s,u,p,d,m⟩
  apply (Full.all (p:=fun xs i => ¬ E xs i) (fun i => localized (q i) (h i))).mono
  intro xs u g
  obtain ⟨v,s,z,p,m,j,k,r,t,y⟩ := g
  obtain ⟨n,w⟩ := b xs v s p m r
  exact u n ⟨⟨v,s,z,p,m,j,k,r,t,y⟩,avoided_outside w⟩

theorem category (A : Tape) (W : List Letter) : CatFull A W := by
  have p : Full (C::W) (fun xs => ∀ e f, ¬ CatFailure A e f xs) :=
    Full.all fun _ => Full.all fun _ => cat_fixed A W _ _
  simp only [Full,Sample] at p
  apply p.mono
  intro xs t
  apply t.mono
  intro g h
  by_contra v
  obtain ⟨e,f,b⟩ := (cat_failure A g xs).mp v
  exact h e f b

theorem mixed (A : Tape) (W : List Letter) : MixFull A W := by
  have p : Full (L::C::W) (fun xs => ∀ r e f a, ¬ MixFailure A r e f a xs) :=
    Full.all fun _ => Full.all fun _ => Full.all fun _ => Full.all fun _ => mix_fixed A W _ _ _ _
  simp only [Full,Sample] at p
  apply p.mono
  intro xs t
  apply t.mono
  intro g h
  apply h.mono
  intro y v
  by_contra z
  obtain ⟨r,e,f,a,b⟩ := (mix_failure A g y xs).mp z
  exact v r e f a b

end CohenWords
