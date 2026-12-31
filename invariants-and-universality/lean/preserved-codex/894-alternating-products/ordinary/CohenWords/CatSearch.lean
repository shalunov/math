import CohenWords.Backward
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

theorem category_search (A : Tape) (W : List Letter) (e f n d : ℕ)
    (q : List Tape → Prop) (h : LocalHigh (C::W) d q)
    (p : ∀ xs, Rect W d.unpair.2 xs → ∀ g, Fits g d.unpair.1 → q (g::xs) →
      ∃ v s, program (bank A xs) e g = data v ∧ program (bank A xs) f g = data s ∧
        ¬ v ⊔ₜ s ≤ₜ bank A xs) :
    ∃ j, Accepts (C::W) A (forward C A 0 e f) d (key n d j) := by
  have u : LocalHigh W d.unpair.2 (fun xs => High C d.unpair.1 (fun g => q (g::xs))) := h
  have v := factor_pos W
  let b := 1 / (2 * factor W)
  have t : 0 < b := by unfold b; positivity
  have m : factor W * b < 1 := by
    unfold b
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨k,H,a⟩ := wins (J:=fun k => Bin k → Finset (Bin k)) W d.unpair.2 u
    (section_open C (forward_open C A 0 e f))
    (fun k => mass (slots k n d)) (fun _ => mass_nonneg _)
    (fun k => mass_total (slots_le _ _ _)) t.le m
    (fun _ H => Nat.pair d.unpair.1 (key n d (rowsCode H)))
    (fun xs g l => by
      have s := (cat_suffix A _ 0 e f n d _ l (p xs g)).eventually (gt_mem_nhds t)
      simp only [sectionTest,Nat.unpair_pair]
      exact s.mono fun _ z => z.le)
  exact ⟨rowsCode H,a⟩

def CatFailure (A : Tape) (e f : ℕ) (xs : List Tape) :=
  ∃ v s, run e (data (bank A xs)) = data v ∧ run f (data (bank A xs)) = data s ∧
    MartinLofRelative (A ⊔ₜ v) s ∧ ¬ v ⊔ₜ s ≤ₜ bank A xs.tail

theorem cat_failure (A : Tape) (g : Tape) (xs : List Tape) :
    ¬ CatEnd A (bank A xs) g ↔ ∃ e f, CatFailure A e f (g::xs) := by
  simp only [CatEnd,not_forall,CatFailure,bank,List.tail_cons]
  constructor
  · rintro ⟨x,y,a,b,t,u⟩
    obtain ⟨e,p⟩ := program_of_le a
    obtain ⟨f,q⟩ := program_of_le b
    exact ⟨e,f,x,y,p,q,t,u⟩
  rintro ⟨e,f,x,y,a,b,t,u⟩
  exact ⟨x,y,le_iff_program.mpr ⟨e,a⟩,le_iff_program.mpr ⟨f,b⟩,t,u⟩

/-- For the actual word, not a hypothetical transfer principle, each
fixed-program category failure is a union of pieces high on no rectangle. -/
theorem category_cover (A : Tape) (W : List Letter) (e f : ℕ) :
    ∃ E : ℕ → List Tape → Prop, (∀ xs, CatFailure A e f xs ↔ ∃ n, E n xs) ∧
      ∀ n d, ¬ LocalHigh (C::W) d (E n) := by
  obtain ⟨J,s,t,y⟩ := witness_levels C A 0 e f (C::W)
  let E (n : ℕ) (xs : List Tape) := CatFailure A e f xs ∧ Avoid C A 0 e f J n xs
  refine ⟨E,fun xs => ⟨fun b => ?_,fun ⟨_,b,_⟩ => b⟩,fun n d h => ?_⟩
  · obtain ⟨v,z,r,u,l,_⟩ := b
    obtain ⟨n,a⟩ := t xs v z r u l
    exact ⟨n,⟨v,z,r,u,l,by assumption⟩,a⟩
  apply failed_search s (forward_open _ _ _ _ _) n d h
  · rintro xs _ ⟨_,v,z,r,u,k⟩ j b c
    exact k _ _ b ((forward_exact _ _ _ _ r u).mp c)
  apply category_search A W e f n d _ h
  rintro xs _ g _ ⟨⟨v,z,r,u,_,l⟩,_⟩
  exact ⟨v,z,r,u,l⟩

end CohenWords
