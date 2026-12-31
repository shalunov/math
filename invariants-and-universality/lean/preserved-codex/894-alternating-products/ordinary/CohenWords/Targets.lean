import CohenWords.Fiber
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

theorem cell_reads {x y : Tape} (e : cell n x = cell n y) (a : i < n) :
    x i = y i := by
  have v : x ∈ rawCylinder (tapePrefix y n) := by
    rw [← (encode_injective e : tapePrefix x n = tapePrefix y n)]
    simp [rawCylinder,prefix_length]
  rw [rawCylinder_at] at v
  exact PiNat.mem_cylinder_iff.mp v i a

theorem separated {x y : Tape} (e : x ≠ y) :
    ∀ᶠ k in atTop, cell k x ≠ cell k y := by
  obtain ⟨i,b⟩ := Function.ne_iff.mp e
  exact (eventually_gt_atTop i).mono fun _ l a => b (cell_reads a l)

theorem separated_bins {N : ℕ} {z : Fin N → Tape} (h : Function.Injective z) :
    ∀ᶠ k in atTop, Function.Injective (fun i => cell k (z i)) := by
  have t : ∀ᶠ k in atTop, ∀ i j, cell k (z i) = cell k (z j) → i = j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ => e
    exact (separated (h.ne e)).mono fun _ v u => (v u).elim
  exact t.mono fun _ u _ _ => u _ _

def pairCell (k : ℕ) (x y : Tape) := Nat.pair (cell k x) (cell k y)
theorem separated_pairs {N : ℕ} {v s : Fin N → Tape}
    (h : Function.Injective (fun i => v i ⊔ₜ s i)) :
    ∀ᶠ k in atTop, Function.Injective (fun i => pairCell k (v i) (s i)) := by
  have t : ∀ᶠ k in atTop, ∀ i j, pairCell k (v i) (s i) = pairCell k (v j) (s j) → i = j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ => e
    by_cases a : v i = v j
    · have b : s i ≠ s j := fun d => e (h (by simp only [a,d]))
      exact (separated b).mono fun _ p u => (p (Nat.pair_eq_pair.mp u).2).elim
    exact (separated a).mono fun _ p u => (p (Nat.pair_eq_pair.mp u).1).elim
  exact t.mono fun _ u _ _ => u _ _

theorem data_inj : Function.Injective data := by
  intro x y e
  funext i
  exact tape_eq (show data x i (tapeNat y i) by rw [e];rfl)

/-- The C range argument supplies arbitrarily many pairs of prefixes,
including the possibility of several distinct outputs in the same row. -/
theorem cat_targets {q : Tape → Prop} (t : High C w q) (e f : ℕ)
    (a : ∀ g, Fits g w → q g → ∃ v s, program X e g = data v ∧
      program X f g = data s ∧ ¬ v ⊔ₜ s ≤ₜ X)
    (N : ℕ) :
    ∃ g v s : Fin N → Tape,
      (∀ i, Fits (g i) w ∧ q (g i) ∧ program X e (g i) = data (v i) ∧
        program X f (g i) = data (s i) ∧ ¬ v i ⊔ₜ s i ≤ₜ X) ∧
      ∀ᶠ k in atTop, Function.Injective (fun i => pairCell k (v i) (s i)) := by
  let F (g : Tape) := merged (program X e g) (program X f g)
  have b (g : Tape) (y : Fits g w) (p : q g) : ∃ z, F g = data z ∧ ¬ z ≤ₜ X := by
    obtain ⟨v,s,u,h,d⟩ := a g y p
    exact ⟨v ⊔ₜ s,by simp only [F,u,h,merge_data],d⟩
  obtain ⟨z,g,h,p⟩ := many_values ((program_given X e).merge (program_given X f))
    ((program_fn X e).merge (program_fn X f)) t b N
  choose v s l u d using fun i => a _ (p i).1 (p i).2.1
  refine ⟨g,v,s,fun i => ⟨(p i).1,(p i).2.1,l i,u i,d i⟩,separated_pairs ?_⟩
  have m (i) : v i ⊔ₜ s i = z i := by
    have k := (p i).2.2.1
    simp only [l i,u i,merge_data] at k
    exact data_inj k
  exact fun i j x => h ((m i).symm.trans (x.trans (m j)))

/-- At C,L the earlier tuple supplies no oracle to the small test.
The good final sections may depend on the chosen category tapes. -/
theorem mix_targets {q : Tape → Tape → Prop} (t : High C w (fun g => High L n (q g)))
    (e : ℕ) (a : ∀ g, Fits g w → High L n (q g) →
        ∃ z, program X e g = data z ∧ ¬ z ≤ₜ X) (N : ℕ) :
    ∃ g z : Fin N → Tape,
      (∀ i, Fits (g i) w ∧ High L n (q (g i)) ∧
        program X e (g i) = data (z i) ∧ ¬ z i ≤ₜ X) ∧
      ∀ᶠ k in atTop, Function.Injective (fun i => cell k (z i)) := by
  obtain ⟨z,g,h,p⟩ := many_values (program_given X e) (program_fn X e) t a N
  exact ⟨g,z,p,separated_bins h⟩

end CohenWords
