import CohenWords.Bins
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

/-- Exact number of different addresses at a given depth. -/
theorem addr_card (k : ℕ) : Fintype.card (Bin k) = 2^k := by
  let U (i : Bin k) := {y | addr k y = i}
  have d : (↑(Finset.univ : Finset (Bin k)) : Set (Bin k)).PairwiseDisjoint U := by
    intro a _ b _ t
    exact Set.disjoint_left.mpr fun _ g h => t ((Eq.symm g).trans h)
  have m (i : Bin k) : MeasurableSet (U i) := by
    obtain ⟨a,_,h⟩ := Finset.mem_image.mp i.property
    have v : addr k a.testBit = i := Subtype.ext h
    rw [← v]
    unfold U
    rw [bin_cyl]
    exact (rawCylinder_open _).measurableSet
  have e := measureReal_biUnion_finset (μ:=fairHaar) d (fun i _ => m i)
  rw [show (⋃ a ∈ Finset.univ, U a) = Set.univ from Set.eq_univ_of_forall
      fun y => mem_iUnion₂.mpr ⟨addr k y,Finset.mem_univ _,rfl⟩] at e
  simp only [U,bin_mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  rw [measureReal_def,measure_univ,ENNReal.toReal_one,← div_eq_mul_inv,eq_div_iff (by positivity),
    one_mul] at e
  exact_mod_cast e.symm

theorem choose_drop (n q b : ℕ) (h : q ≤ n) (t : b ≤ n) :
    ((n-b).choose q : ℝ) ≤ (n.choose q : ℝ) * (1 - (q:ℝ)/n)^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have a : 0 < n := by omega
    have v : (q:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast h)
    have d : 0 ≤ (1:ℝ)-q/n := sub_nonneg.mpr v
    by_cases y : n-(b+1) < q
    · rw [Nat.choose_eq_zero_of_lt y,Nat.cast_zero]
      exact mul_nonneg (by positivity) (pow_nonneg d _)
    let m := n-(b+1)
    have f : n-b = m+1 := by unfold m;omega
    have g : ((m+1:ℕ):ℝ) > 0 := by positivity
    have s : ((m.choose q):ℝ) = ((m+1).choose q:ℝ) * (1 - (q:ℝ)/(m+1:ℕ)) := by
      have e := congrArg (fun u : ℕ => (u:ℝ)) (Nat.choose_mul_succ_eq m q)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by unfold m;omega)] at e
      rw [← div_self (ne_of_gt g),← sub_div,← mul_div_assoc,eq_div_iff (ne_of_gt g)]
      exact e
    have k : (1:ℝ)-q/(m+1:ℕ) ≤ 1-q/n := by
      exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) g
        (by exact_mod_cast (show m+1 ≤ n by omega))) _
    rw [pow_succ,← mul_assoc]
    exact s.le.trans ((mul_le_mul_of_nonneg_left k (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by rw [← f];exact ih (by omega)) d))

variable {I : Type} [Fintype I] [DecidableEq I]

def rowWeight (q : ℕ) (a : Finset I) : ℝ :=
  if a.card = q then 1 / (Fintype.card I).choose q else 0

theorem row_miss (q : ℕ) (s : Finset I) :
    (∑ a : Finset I, if Disjoint a s then rowWeight q a else 0) =
    ((Fintype.card I - s.card).choose q : ℝ) / (Fintype.card I).choose q := by
  let z := Finset.univ \ s
  have e (a : Finset I) :
      (if Disjoint a s then rowWeight q a else 0) =
        if a ∈ z.powersetCard q then (1:ℝ) / (Fintype.card I).choose q else 0 := by
    have t : a ⊆ z ↔ Disjoint a s := by
      simp only [Finset.subset_iff,z,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.disjoint_left]
    by_cases l : Disjoint a s <;> simp [Finset.mem_powersetCard,t,l,rowWeight]
  simp_rw [e]
  rw [← Finset.sum_filter]
  rw [show Finset.univ.filter (fun a => a ∈ z.powersetCard q) = z.powersetCard q from by ext; simp,
    Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul,
    show z.card = Fintype.card I - s.card from by
      unfold z;rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]]
  rw [← mul_div_assoc,mul_one]

theorem row_total {q : ℕ} (t : q ≤ Fintype.card I) : ∑ a : Finset I, rowWeight q a = 1 := by
  have h := row_miss q (∅ : Finset I)
  have d : (0:ℝ) < (Fintype.card I).choose q := by exact_mod_cast Nat.choose_pos t
  simpa [div_self d.ne'] using h

end CohenWords
