import CohenWords.MixSuffix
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

variable {η bnd : ℝ} {N : ℕ} {z g : Fin N → Tape}

theorem mixed_search (A : Tape) (W : List Letter) (r e f a n d : ℕ)
    (q : List Tape → Prop) (h : LocalHigh (L::C::W) d q)
    (p : ∀ xs, Rect W d.unpair.2.unpair.2 xs → ∀ g y, Fits g d.unpair.2.unpair.1 →
      Fits y d.unpair.1 → q (y::g::xs) →
      ∃ z, program (bank A xs) a g = data z ∧ ¬ z ≤ₜ bank A xs ∧
        Problem A (bank A xs ⊔ₜ g) z r e f y) :
    ∃ j, Accepts (L::C::W) A (forward L A r e f) d (key n d j) := by
  obtain ⟨η,b,N,u,v,c,y,t⟩ := rates_exist d n W
  have l : LocalHigh W d.unpair.2.unpair.2 (fun xs =>
    High C d.unpair.2.unpair.1 (fun g => High L d.unpair.1 (fun y => q (y::g::xs)))) := h
  have nneg : 0 ≤ (1-η)^N+3*b :=
    add_nonneg (pow_nonneg (sub_nonneg.mpr v) _) (mul_nonneg (by norm_num) c)
  obtain ⟨k,H,o⟩ := wins (J:=fun k => Bin k → Bool) W d.unpair.2.unpair.2 l
    (section_open C (section_open L (forward_open L A r e f)))
    (fun _ => weight η) (fun _ => weight_ge u.le v)
    (fun _ => weight_one _) nneg t
    (fun _ H => Nat.pair d.unpair.2.unpair.1 (Nat.pair d.unpair.1 (key n d (binCode H))))
    (fun xs g i => by
      have s := mix_suffix A _ r e f n d _ _ a (fun z w => q (w::z::xs))
        i (p xs g) N u v c y
      simp only [sectionTest,Nat.unpair_pair]
      exact s)
  exact ⟨binCode H,o⟩

def MixFailure (A : Tape) (r e f a : ℕ) (xs : List Tape) :=
  ∃ v s z, run e (data (bank A xs)) = data v ∧ run f (data (bank A xs)) = data s ∧
    run a (data (bank A xs.tail)) = data z ∧ ¬ z ≤ₜ bank A xs.tail.tail ∧
    MartinLofRelative (A ⊔ₜ v) s ∧ run r (data (A ⊔ₜ v ⊔ₜ s)) = data z ∧ ¬ z ≤ₜ A ⊔ₜ v

theorem mix_failure (A : Tape) (g y : Tape) (xs : List Tape) :
    ¬ MixEnd A (bank A xs) g y ↔ ∃ r e f a, MixFailure A r e f a (y::g::xs) := by
  simp only [MixEnd,Recover,not_forall,MixFailure,bank,List.tail_cons]
  constructor
  · rintro ⟨z,t,d,v,s,a,b,p,q,l⟩
    obtain ⟨i,u⟩ := program_of_le t
    obtain ⟨r,k⟩ := program_of_le q
    obtain ⟨e,m⟩ := program_of_le a
    obtain ⟨f,n⟩ := program_of_le b
    exact ⟨r,e,f,i,v,s,z,m,n,u,d,p,k,l⟩
  rintro ⟨r,e,f,i,v,s,z,m,n,u,d,p,k,l⟩
  exact ⟨z,le_iff_program.mpr ⟨i,u⟩,d,v,s,le_iff_program.mpr ⟨e,m⟩,
    le_iff_program.mpr ⟨f,n⟩,p,le_iff_program.mpr ⟨r,k⟩,l⟩

/-- Every fixed-program mixed failure is a countable union of pieces,
none high on any ordered rectangle. -/
theorem mixed_cover (A : Tape) (W : List Letter) (r e f a : ℕ) :
    ∃ E : ℕ → List Tape → Prop, (∀ xs, MixFailure A r e f a xs ↔ ∃ n, E n xs) ∧
      ∀ n d, ¬ LocalHigh (L::C::W) d (E n) := by
  obtain ⟨J,s,t,_⟩ := witness_levels L A r e f (L::C::W)
  let E (n : ℕ) (xs : List Tape) := MixFailure A r e f a xs ∧ Avoid L A r e f J n xs
  refine ⟨E,fun xs => ⟨fun b => ?_,fun ⟨_,b,_⟩ => b⟩,fun n d h => ?_⟩
  · obtain ⟨v,y,z,g,u,p,q,l,m,b⟩ := b
    obtain ⟨n,a⟩ := t xs v y g u l
    exact ⟨n,⟨v,y,z,g,u,p,q,l,m,b⟩,a⟩
  apply failed_search s (forward_open _ _ _ _ _) n d h
  · rintro xs _ ⟨_,v,z,r,u,k⟩ j b c
    exact k _ _ b ((forward_exact _ _ _ _ r u).mp c)
  apply mixed_search A W r e f a n d _ h
  rintro xs _ g y _ _ ⟨⟨v,s,z,x,w,l,d,_,p,q⟩,_⟩
  exact ⟨z,l,d,v,s,x,w,p,q⟩

end CohenWords
