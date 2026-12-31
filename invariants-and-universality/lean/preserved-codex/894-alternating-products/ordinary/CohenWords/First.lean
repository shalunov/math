import CohenWords.Limit
import CohenWords.CatSearch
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

def prior (k : ℕ) (z : Fin N → Tape) (i : Fin N) :=
  (Finset.Iio i).image (fun j => addr k (z j))

def branch (η : ℝ) (z : Fin N → Tape) (i : Fin N) (k : ℕ) (H : Bin k → Bool) :=
  if first (prior k z i) (addr k (z i)) H then weight η H else 0

theorem branch_ge (u : 0 ≤ η) (v : η ≤ 1) (i : Fin N) (k : ℕ) (H : Bin k → Bool) :
    0 ≤ branch η z i k H := by
  unfold branch
  split
  · exact weight_ge u v _
  exact le_rfl

theorem prior_bound (h : Function.Injective z) :
    ∀ᶠ k in atTop, Function.Injective (fun i => addr k (z i)) := by
  apply (separated_bins h).mono
  exact fun _ t _ _ e => t (congrArg Subtype.val e)

theorem prior_off (h : Function.Injective (fun i => addr k (z i))) (i : Fin N) :
    addr k (z i) ∉ prior k z i := by
  intro t
  obtain ⟨a,b,e⟩ := Finset.mem_image.mp t
  exact (Finset.mem_Iio.mp b).ne (h e)

theorem branch_probability (h : Function.Injective (fun i => addr k (z i))) (i : Fin N) :
    chance η (first (prior k z i) (addr k (z i))) = (1-η)^i.val * η := by
  rw [first_prob (prior_off h i),prior,Finset.card_image_of_injective _ h,Fin.card_Iio]

theorem branch_cases (H : Bin k → Bool) (z : Fin N → Tape) :
    (∀ i, H (addr k (z i)) = false) ∨ ∃ i, first (prior k z i) (addr k (z i)) H := by
  by_cases p : ∃ i, H (addr k (z i)) = true
  · let S := Finset.univ.filter (fun i => H (addr k (z i)) = true)
    obtain ⟨i,h⟩ := p
    have l : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    refine .inr ⟨S.min' l,?_,?_⟩
    · intro b u
      obtain ⟨j,e,rfl⟩ := Finset.mem_image.mp u
      apply Bool.eq_false_iff.mpr
      intro q
      exact (Finset.mem_Iio.mp e).not_ge (S.min'_le j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩))
    intro y t
    rw [Finset.mem_singleton.mp t]
    exact (Finset.mem_filter.mp (S.min'_mem l)).2
  exact .inl fun i => Bool.eq_false_iff.mpr (fun t => p ⟨i,t⟩)

theorem joint_bound (u : 0 ≤ η) (v : η ≤ 1)
    (h : Function.Injective (fun i => addr k (z i))) (p : (Bin k → Bool) → Prop)
    (q : Fin N → (Bin k → Bool) → Prop)
    (s : ∀ H, p H → ∀ i, q i H) :
    chance η p ≤ (1-η)^N + ∑ i, risk (branch η z i k) (q i) := by
  rw [← miss_prob h]
  unfold chance risk
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun i H => @ite ℝ (q i H) (Classical.propDecidable _) (branch η z i k H) 0)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro H _
  have b : 0 ≤ (∑ i, @ite ℝ (q i H) (Classical.propDecidable _) (branch η z i k H) 0) := by
    apply Finset.sum_nonneg
    intro i _
    split
    · exact branch_ge u v _ _ _
    exact le_rfl
  by_cases t : p H
  · rw [ite_eq_left t]
    rcases branch_cases H z with m|⟨i,m⟩
    · split
      · exact le_add_of_nonneg_right b
      rename_i e
      exact (e m).elim
    apply le_add_of_nonneg_of_le
    · split
      · exact weight_ge u v _
      exact le_rfl
    have a (j : Fin N) (_ : j ∈ Finset.univ) :
        0 ≤ @ite ℝ (q j H) (Classical.propDecidable _) (branch η z j k H) 0 := by
      split
      · exact branch_ge u v _ _ _
      exact le_rfl
    exact le_trans (by simp only [s _ t i,ite_true,branch,m,le_refl])
      (Finset.single_le_sum a (Finset.mem_univ i))
  rw [ite_eq_right t]
  apply add_nonneg _ b
  split
  · exact weight_ge u v _
  exact le_rfl

theorem sum_rates (N : ℕ) (v : η ≤ 1) (c : 0 ≤ bnd) :
    (∑ i : Fin N, 3 * ((1-η)^i.val * η * bnd)) ≤ 3 * bnd := by
  rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun i => (1-η)^i)]
  have h := geom_sum_mul_neg (1-η) N
  rw [sub_sub_cancel] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left c
    (sub_le_self _ (pow_nonneg (sub_nonneg.mpr v) _))) (by norm_num)

end CohenWords
