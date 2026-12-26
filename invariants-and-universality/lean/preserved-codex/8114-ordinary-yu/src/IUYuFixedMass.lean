import IUYuRelativeGameOn871

open Set MeasureTheory Descriptive
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.ConeGame8111 (board ban cap records)

namespace InvariantsUniversality.Chapter8.YuRawCone8114

variable (P : Tape → Tree.body (board (3/4) (1/8)))
  (h : ∀ {b b' : Tape} (n : ℕ), (∀ i < n, b i = b' i) →
    ban (P b).val n = ban (P b').val n)

def padBits {n : ℕ} (w : Fin n → Bool) : Tape :=
  fun i => if hi : i < n then w ⟨i, hi⟩ else false

include h

theorem fixed_prefix_union (n : ℕ) :
    (⋃ b : Tape, (ban (P b).val n).carrier) =
      ⋃ w : Fin n → Bool, (ban (P (padBits w)).val n).carrier := by
  apply Subset.antisymm
  · refine iUnion_subset fun b => ?_
    let w : Fin n → Bool := fun i => b i.val
    have eq : ban (P b).val n = ban (P (padBits w)).val n :=
      h n fun i hi => by simp [padBits, hi, w]
    rw [eq]
    exact subset_iUnion (fun v : Fin n → Bool => (ban (P (padBits v)).val n).carrier) w
  · exact iUnion_subset fun w =>
      subset_iUnion (fun b : Tape => (ban (P b).val n).carrier) (padBits w)

theorem fixed_opening (b : Tape) :
    (⋃ b' : Tape, (ban (P b').val 0).carrier) = (ban (P b).val 0).carrier := by
  apply Subset.antisymm _ (subset_iUnion (fun b' : Tape => (ban (P b').val 0).carrier) b)
  refine iUnion_subset fun b' => ?_
  rw [h (b := b') (b' := b) 0 (fun _ hi => (Nat.not_lt_zero _ hi).elim)]

theorem fixed_stage_bound (n : ℕ) :
    fairHaar (⋃ b : Tape, (ban (P b).val n).carrier) ≤
      (2 : ℝ≥0∞)^n * cap (3/4) (1/8) n := by
  rw [fixed_prefix_union P h n]
  calc
    _ ≤ ∑ w : Fin n → Bool, fairHaar (ban (P (padBits w)).val n).carrier :=
      measure_iUnion_fintype_le fairHaar _
    _ ≤ ∑ _w : Fin n → Bool, cap (3/4) (1/8) n :=
      Finset.sum_le_sum fun w _ => (records (P (padBits w))).2.2.2 n
    _ = _ := by simp [nsmul_eq_mul]

omit h in
private theorem weighted_cap (n : ℕ) :
    (2 : ℝ≥0∞)^(n+1) * cap (3/4) (1/8) (n+1) =
      ENNReal.ofReal ((1:ℝ)/8/2/2^n) := by
  rw [cap, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [show (4:ℝ) = 2 * 2 by norm_num, mul_pow, pow_succ]
  field_simp

theorem fixed_union_bound :
    fairHaar (⋃ n : ℕ, ⋃ b : Tape, (ban (P b).val n).carrier) ≤
      ENNReal.ofReal (7/8) := by
  let U (n : ℕ) := ⋃ b : Tape, (ban (P b).val n).carrier
  have first : fairHaar (U 0) ≤ ENNReal.ofReal (3/4) := by
    dsimp only [U]
    rw [fixed_opening P h (fun _ => false)]
    simpa only [cap, Rat.cast_div, Rat.cast_ofNat] using
      (records (P (fun _ => false))).2.2.2 0
  have tail : fairHaar (⋃ n : ℕ, U (n+1)) ≤ ENNReal.ofReal (1/8) := by
    calc
      _ ≤ ∑' n : ℕ, fairHaar (U (n+1)) := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ((1:ℝ)/8/2/2^n) :=
        ENNReal.tsum_le_tsum fun n => (fixed_stage_bound P h (n+1)).trans_eq (weighted_cap n)
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (summable_geometric_two' (1/8)), tsum_geometric_two']
  change fairHaar (⋃ n : ℕ, U n) ≤ _
  rw [← union_iUnion_nat_succ U]
  refine (measure_union_le _ _).trans ((add_le_add first tail).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem fixed_mass :
    ∃ K : Set Tape, IsClosed K ∧ 0 < fairHaar K ∧
      ∀ b n, ∀ y ∈ K, y ∉ (ban (P b).val n).carrier := by
  let U := ⋃ n : ℕ, ⋃ b : Tape, (ban (P b).val n).carrier
  have ho : IsOpen U := isOpen_iUnion fun n => isOpen_iUnion fun b =>
    (ban (P b).val n).carrier_clopen.2
  refine ⟨Uᶜ, ho.isClosed_compl, ?_, fun b n y hy hban =>
    hy (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨b, hban⟩⟩)⟩
  rw [prob_compl_eq_one_sub ho.measurableSet]
  apply tsub_pos_of_lt
  refine (fixed_union_bound P h).trans_lt ?_
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end InvariantsUniversality.Chapter8.YuRawCone8114
