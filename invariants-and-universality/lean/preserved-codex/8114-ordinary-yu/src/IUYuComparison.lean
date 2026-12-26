import IUYuSplitting

open Set Filter MeasureTheory
open scoped ENNReal Topology
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode)
open InvariantsUniversality.Chapter8.ConeGame8111 (cap)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeOracle)
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.Chapter8.YuRawCone8114

noncomputable def splitScale (i : ℕ) : ℝ := 8 * 4^(i+1)

/-- An oracle presentation by increasing clopens, finite differences,
    and one-sided dyadic names of the open set and its finite stages. -/
def EffectiveOpen (b : Tape) (U : Set Tape) : Prop :=
  ∃ (H : ℕ → ClopenCode) (D : ℕ → ℕ → ClopenCode) (A L : ℕ → ℕ),
    (⋃ i, (H i).carrier) = U ∧ Monotone (fun i => (H i).carrier) ∧
    (∀ i j, i ≤ j → (D i j).carrier = (H j).carrier \ (H i).carrier) ∧
    ActualTotalRecursiveIn (tapeOracle b) (fun i => Encodable.encode (H i)) ∧
    ActualTotalRecursiveIn (tapeOracle b)
      (fun p => Encodable.encode (D p.unpair.1 p.unpair.2)) ∧
    ActualTotalRecursiveIn (tapeOracle b) A ∧ ActualTotalRecursiveIn (tapeOracle b) L ∧
    (∀ i, fairHaar.real U ≤ (A i : ℝ) / splitScale i ∧
      (A i : ℝ) / splitScale i ≤ fairHaar.real U + 1 / splitScale i) ∧
    (∀ i, (L i : ℝ) / splitScale i ≤ fairHaar.real (H i).carrier ∧
      fairHaar.real (H i).carrier ≤ (L i : ℝ) / splitScale i + 1 / splitScale i)

/-- A zero certifies that the rounded upper bound on the remainder
    is strictly below the next ban allowance. -/
def splitComparison (A L : ℕ → ℕ) (n i : ℕ) : ℕ :=
  (if i < n then 1 else 0) + (A i + 1 - (L i + 4^(i-n)))

private theorem four_pow_recursive {O : Set (ℕ →. ℕ)} :
    ActualTotalRecursiveIn O (fun i => 4^i) := by
  let step := fun x : ℕ => 4*x
  have hit : ActualTotalRecursiveIn O (fun p => (step^[p.unpair.2]) p.unpair.1) :=
    recursiveIn_iterated_step (ActualTotalRecursiveIn.mulConst 4)
  have he (n : ℕ) : (step^[n]) 1 = 4^n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']
  have ht := ActualTotalRecursiveIn.comp hit (.pair (.const 1) .id)
  simpa only [Function.comp_def, Nat.unpair_pair, he] using ht

theorem splitComparison_recursive {O : Set (ℕ →. ℕ)} {A L : ℕ → ℕ}
    (hA : ActualTotalRecursiveIn O A) (hL : ActualTotalRecursiveIn O L) :
    ActualTotalRecursiveIn O (fun p => splitComparison A L p.unpair.1 p.unpair.2) :=
  .sum (.lessThan .right .left)
    (.diff (.comp .succ (.comp hA .right))
      (.sum (.comp hL .right) (.comp four_pow_recursive (.diff .right .left))))

private theorem scale_pos (n : ℕ) : 0 < splitScale n := by
  unfold splitScale
  positivity

private theorem scale_limit : Tendsto (fun i => 1 / splitScale i) atTop (𝓝 0) := by
  have he (i : ℕ) : 1 / splitScale i = (1/32:ℝ) * (1/4)^i := by
    rw [splitScale, pow_succ, div_pow, one_pow]
    field_simp
    ring
  simp_rw [he]
  have ht : Tendsto (fun i : ℕ => (1/4:ℝ)^i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [mul_zero] using ht.const_mul (1/32)

private theorem next_cap (n : ℕ) :
    cap (3/4) (1/8) (n+1) = ENNReal.ofReal (1 / splitScale n) := by
  rw [cap, splitScale, div_mul_eq_div_div]
  push_cast
  rfl

theorem splitComparison_zero (A L : ℕ → ℕ) (n i : ℕ) :
    splitComparison A L n i = 0 ↔
      n ≤ i ∧ (A i : ℝ) / splitScale i - (L i : ℝ) / splitScale i < 1 / splitScale n := by
  have ht : splitComparison A L n i = 0 ↔ n ≤ i ∧ A i < L i + 4^(i-n) := by
    unfold splitComparison
    split <;> omega
  rw [ht]
  refine and_congr_right fun h => ?_
  have sc : (4:ℝ)^(i-n) / splitScale i = 1 / splitScale n := by
    rw [div_eq_div_iff (scale_pos i).ne' (scale_pos n).ne', one_mul]
    unfold splitScale
    rw [← mul_assoc, mul_comm _ (8:ℝ), mul_assoc, ← pow_add,
      show i - n + (n+1) = i+1 by omega]
  rw [← sc, ← sub_div, div_lt_div_iff_of_pos_right (scale_pos i),
    sub_lt_iff_lt_add, add_comm ((4:ℝ)^(i-n))]
  norm_cast

theorem splitComparison_valid (U : Set Tape) (H : ℕ → ClopenCode) (A L : ℕ → ℕ)
    (hU : (⋃ i, (H i).carrier) = U) (hm : Monotone (fun i => (H i).carrier))
    (ha : ∀ i, fairHaar.real U ≤ (A i : ℝ) / splitScale i ∧
      (A i : ℝ) / splitScale i ≤ fairHaar.real U + 1 / splitScale i)
    (hl : ∀ i, (L i : ℝ) / splitScale i ≤ fairHaar.real (H i).carrier ∧
      fairHaar.real (H i).carrier ≤ (L i : ℝ) / splitScale i + 1 / splitScale i) :
    (∀ n i, splitComparison A L n i = 0 →
      fairHaar (U \ (H i).carrier) < cap (3/4) (1/8) (n+1)) ∧
    (∀ n, ∀ᶠ i in atTop, splitComparison A L n i = 0) := by
  have sub (i : ℕ) : (H i).carrier ⊆ U := by
    rw [← hU]
    exact subset_iUnion (fun j => (H j).carrier) i
  have remainder (i : ℕ) :
      fairHaar.real (U \ (H i).carrier) = fairHaar.real U - fairHaar.real (H i).carrier :=
    measureReal_sdiff (sub i) (H i).carrier_clopen.1.measurableSet
  constructor
  · intro n i hz
    have hi := ((splitComparison_zero A L n i).mp hz).2
    rw [next_cap, ← ofReal_measureReal (measure_ne_top fairHaar (U \ (H i).carrier))]
    apply (ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr (scale_pos n))).mpr
    rw [remainder]
    exact (sub_le_sub (ha i).1 (hl i).1).trans_lt hi
  · intro n
    have hr : Tendsto (fun i => fairHaar.real (U \ (H i).carrier)) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal_zero_iff (fun i => measure_ne_top _ _)).mpr
        (residue_tendsto_zero H U hU hm)
    have ht : Tendsto (fun i => fairHaar.real (U \ (H i).carrier) +
        1 / splitScale i + 1 / splitScale i) atTop (𝓝 0) := by
      simpa only [add_zero] using (hr.add scale_limit).add scale_limit
    filter_upwards [eventually_ge_atTop n,
      ht.eventually (gt_mem_nhds (one_div_pos.mpr (scale_pos n)))] with i hni hi
    refine (splitComparison_zero A L n i).mpr ⟨hni, ?_⟩
    refine lt_of_le_of_lt ?_ hi
    rw [remainder]
    linarith only [(ha i).2, (hl i).2]

theorem effective_split (b : Tape) (U : Set Tape) (ho : EffectiveOpen b U)
    (hmass : fairHaar U ≤ ENNReal.ofReal (1/2)) :
    ∃ B : ℕ → ClopenCode, (∀ n, fairHaar (B n).carrier ≤ cap (3/4) (1/8) n) ∧
      ActualTotalRecursiveIn (tapeOracle b) (fun n => Encodable.encode (B n)) ∧
      (⋃ n, (B n).carrier) = U := by
  obtain ⟨H, D, A, L, hU, hm, hd, hrH, hrD, hrA, hrL, ha, hl⟩ := ho
  obtain ⟨hsound, hlive⟩ := splitComparison_valid U H A L hU hm ha hl
  exact split_bans b U H D (splitComparison A L) hU hm hmass hd hrH hrD
    (splitComparison_recursive hrA hrL) hsound (fun n => (hlive n).exists)

end InvariantsUniversality.Chapter8.YuRawCone8114
