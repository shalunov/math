import CohenWords.Category
import CohenWords.Weak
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

open FirstJump.Prescribed (OneGeneric)

theorem generic_strict (g : OneGeneric A G) : ¬ G ≤ₜ A := by
  intro a
  have o : Opens A (fun y i => y i ≠ G i) := by
    have h := ((given_right A).read .id (.const 0)).and (op_check (Check.eq a (.const 1)))
    have k := ((given_right A).read .id (.const 1)).and (op_check (Check.eq a (.const 0)))
    refine (h.or k).congr fun y i => ?_
    cases p : y i <;> cases q : G i <;> simp [data,tapeNat,p,q]
  have t : Opens A (fun y _ => ∃ i, y i ≠ G i) :=
    op_ex (U:=fun y _ i => y i ≠ G i) (o.sub .right)
  rcases decide_family g t 0 with ⟨_,e⟩|⟨w,u,h⟩
  · exact e rfl
  let x : Tape := Function.update G w.unpair.1 (!(G w.unpair.1))
  refine h x (fun i l => ?_) ⟨w.unpair.1,?_⟩
  · simp only [x,tapeNat,Function.update_of_ne (ne_of_lt l)]
    exact u i l
  simp [x]

theorem generic_path (g : OneGeneric A G) :
    Path (δ A) (δ (A ⊔ₜ G)) [(C,δ A)] := by
  have d := generic_strict g
  have b : CatEnd A A G := fun _ _ _ h k => (no_random g h (ml_mono (below_l _ _) k)).elim
  exact .more (fresh (.refl A) d) (cat_step b d (.inl rfl)) .stop

theorem decode_generic (g : OneGeneric A G) :
    decode (δ A) (δ (A ⊔ₜ G)) = [(C,δ A)] := decode_eq (generic_path g)

/-- Only the target G is needed to read the pair C,L. This avoids requiring
the whole mixed-word part of 3.1 from the ordinary theorem. -/
theorem decode_pair (g : OneGeneric A G) (m : MartinLofRelative (A ⊔ₜ G) T)
    (r : Recover A (A ⊔ₜ G) G T) :
    decode (δ A) (δ (A ⊔ₜ G ⊔ₜ T)) = [(C,δ A),(L,δ (A ⊔ₜ G))] := by
  have x : Recover A (A ⊔ₜ G) (A ⊔ₜ G) T := by
    intro V S u v s z
    exact join_le (below_l _ _) (r V S u v s ((below_r _ _).trans z))
  exact decode_eq (.more (fresh (below_l _ _) (ml_strict m))
    (fair_step (below_l _ _) m (.inr x)) (generic_path g))

theorem weak_pair (g : OneGeneric A G) (r : ∀ᵐ t ∂fairHaar, Recover A (A ⊔ₜ G) G t)
    (w : WeakThree (A ⊔ₜ G) T) :
    decode (δ A) (δ (A ⊔ₜ G ⊔ₜ T)) = [(C,δ A),(L,δ (A ⊔ₜ G))] :=
  decode_pair g w.random (generic_weak r w)

theorem full_pair (A : Tape)
    (r : ∀ G, OneGeneric A G → ∀ᵐ t ∂fairHaar, Recover A (A ⊔ₜ G) G t) :
    Full [L,C] (fun xs => decode (δ A) (δ (bank A xs)) = (cuts A [L,C] xs).reverse) := by
  simp only [Full,Sample,bank,cuts,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  exact (generic_full A).mono fun g h => (weak_conull _).mono fun _ w => weak_pair h (r g h) w

end CohenWords
