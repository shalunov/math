import CohenWords.First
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

def binCode (H : Bin k → Bool) := (table_words k H).choose
def rate (d n : ℕ) := 1 / (2:ℝ)^(d+n+2)

def suffixTest (A Y : Tape) (r e f n d : ℕ) (k : ℕ) (H : Bin k → Bool) (y : Tape) :=
  forward L A r e f (Y ⊔ₜ y) (key n d (binCode H))

theorem suffix_open (A Y : Tape) (r e f n d : ℕ) (k : ℕ) (H : Bin k → Bool) :
    IsOpen {y | suffixTest A Y r e f n d k H y} :=
  ((forward_open L A r e f).topology _).preimage
    (join_continuous.comp (continuous_const.prodMk continuous_id))

def Problem (A Y Z : Tape) (r e f : ℕ) (y : Tape) :=
  ∃ V S, program Y e y = data V ∧ program Y f y = data S ∧
    run r (data (A ⊔ₜ V ⊔ₜ S)) = data Z ∧ ¬ Z ≤ₜ A ⊔ₜ V

theorem hits_selected {n d e f : ℕ} {H : Bin k → Bool}
    (g : program Y e T = data V) (a : program Y f T = data S)
    (b : run r (data (A ⊔ₜ V ⊔ₜ S)) = data Z)
    (h : H (addr k Z) = true) (c : cost r (A ⊔ₜ V) H < rate d n) :
    suffixTest A Y r e f n d k H T := by
  obtain ⟨p,q⟩ := (table_words k H).choose_spec n d
  unfold suffixTest binCode
  apply mix_table g a b ((q _).mpr h)
  rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by unfold credit fairTestBudget;finiteness),
    ← measureReal_def,law_cost _ _ _ p q,credit_real]
  simpa only [rate,depth,key,Nat.unpair_pair] using c

theorem branch_loss (n d e f : ℕ) (i : Fin N)
    (p : Problem A Y (z i) r e f T) (t : Function.Injective z)
    (u : 0 < η) (v : η ≤ 1) (b : η + η ≤ bnd * rate d n) :
    ∀ᶠ k in atTop,
      risk (branch η z i k) (fun H => ¬ suffixTest A Y r e f n d k H T) ≤
        (1-η)^i.val * η * bnd := by
  obtain ⟨V,S,a,c,h,g⟩ := p
  filter_upwards [prior_bound t,eventual_loss r g u u.le v] with k l j
  have s := j (prior k z i) (prior_off l i) (rate d n)
  rw [branch_probability l i] at s
  have m : 0 ≤ (1-η)^i.val * η := mul_nonneg (pow_nonneg (sub_nonneg.mpr v) _) u.le
  have y := s.trans (mul_le_mul_of_nonneg_left b m)
  rw [← mul_assoc] at y
  apply le_trans _ (le_of_mul_le_mul_right y (show 0 < rate d n by unfold rate;positivity))
  unfold risk chance
  apply Finset.sum_le_sum
  intro H _
  by_cases a₀ : first (prior k z i) (addr k (z i)) H
  · by_cases a₁ : rate d n ≤ cost r (A ⊔ₜ V) H
    · simp only [a₀,a₁,true_and,ite_true,branch]
      split
      · exact le_rfl
      exact weight_ge u.le v H
    have w := hits_selected (n:=n) (d:=d) a c h (a₀.2 _ (Finset.mem_singleton_self _)) (lt_of_not_ge a₁)
    simp [w,a₁]
  simp [branch,a₀]

theorem branch_average (n d e f : ℕ) (i : Fin N)
    (p : High L w (Problem A Y (z i) r e f)) (t : Function.Injective z)
    (u : 0 < η) (v : η ≤ 1) (c : 0 ≤ bnd) (b : η + η ≤ bnd * rate d n) :
    ∀ᶠ k in atTop,
      risk (branch η z i k) (fun H => ¬ Accepted L w (suffixTest A Y r e f n d k H)) ≤
        3 * ((1-η)^i.val * η * bnd) :=
  average_measure p _ (suffix_open _ _ _ _ _ _ _) _ (branch_ge u.le v i)
    (mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr v) _) u.le) c)
    (fun _ _ t' => branch_loss _ _ _ _ i t' t u v b)

end CohenWords
