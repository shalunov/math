import IUYuRelativeGameOn871

open Set Filter MeasureTheory
open scoped ENNReal Topology
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode)
open InvariantsUniversality.Chapter8.ConeGame8111 (cap)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeOracle)
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.Chapter8.YuRawCone8114

theorem residue_tendsto_zero (H : ℕ → ClopenCode) (U : Set Tape)
    (hU : (⋃ i, (H i).carrier) = U) (hm : Monotone (fun i => (H i).carrier)) :
    Tendsto (fun i => fairHaar (U \ (H i).carrier)) atTop (𝓝 0) := by
  have mU : MeasurableSet U := by
    rw [← hU]
    exact MeasurableSet.iUnion fun i => (H i).carrier_clopen.1.measurableSet
  have ha : Antitone (fun i => U \ (H i).carrier) := by
    intro i j hij y hy
    exact ⟨hy.1, fun hi => hy.2 (hm hij hi)⟩
  have ht := tendsto_measure_iInter_atTop (μ := fairHaar)
    (fun i => (mU.diff (H i).carrier_clopen.1.measurableSet).nullMeasurableSet)
    ha ⟨0, measure_ne_top _ _⟩
  rw [← sdiff_iUnion, hU, sdiff_self, measure_empty] at ht
  exact ht

/-- For every row, the first zero is computed by minimization on the actual oracle. -/
theorem least_witness_recursive {O : Set (ℕ →. ℕ)} (T : ℕ → ℕ → ℕ)
    (hrT : ActualTotalRecursiveIn O (fun p => T p.unpair.1 p.unpair.2))
    (hlive : ∀ n, ∃ i, T n i = 0) :
    ActualTotalRecursiveIn O (fun n => Nat.find (hlive n)) := by
  let f := fun n i => Part.map (fun m => decide (m = 0))
    (Part.some (T (Nat.pair n i).unpair.1 (Nat.pair n i).unpair.2))
  have eq : (fun n => Nat.rfind (f n)) = (fun n => Part.some (Nat.find (hlive n))) := by
    funext n
    apply Part.eq_some_iff.mpr
    apply Nat.mem_rfind.mpr
    constructor
    · simp [f, Nat.find_spec (hlive n)]
    · intro i hi
      simp [f, Nat.find_min (hlive n) hi]
  unfold ActualTotalRecursiveIn
  rw [← eq]
  exact Nat.RecursiveIn.rfind hrT

/-- Later stages retain every earlier discovery, and always advance at least once. -/
def splitStage (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => k 0
  | n+1 => max (splitStage k n + 1) (k (n+1))

theorem splitStage_recursive {O : Set (ℕ →. ℕ)} {k : ℕ → ℕ} (hk : ActualTotalRecursiveIn O k) :
    ActualTotalRecursiveIn O (splitStage k) := by
  let step (p : ℕ) := Nat.pair (p.unpair.1+1)
    ((p.unpair.2+1) + (k (p.unpair.1+1) - (p.unpair.2+1)))
  have hs : ActualTotalRecursiveIn O step :=
    .pair (.comp .succ .left) (.sum (.comp .succ .right)
      (.diff (.comp hk (.comp .succ .left)) (.comp .succ .right)))
  have hit : ActualTotalRecursiveIn O (fun p => (step^[p.unpair.2]) p.unpair.1) :=
    recursiveIn_iterated_step hs
  have he (n : ℕ) : (step^[n]) (Nat.pair 0 (k 0)) = Nat.pair n (splitStage k n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [step, Nat.unpair_pair, splitStage]
      exact congrArg (Nat.pair (n+1)) (by omega)
  have eq : splitStage k =
      (fun p : ℕ => p.unpair.2) ∘ ((fun p : ℕ => (step^[p.unpair.2]) p.unpair.1) ∘
        (fun n => Nat.pair (Nat.pair 0 (k 0)) n)) := by
    funext n
    simp only [Function.comp_apply, Nat.unpair_pair, he]
  rw [eq]
  exact .comp .right (.comp hit (.pair (.const _) .id))

/-- Subdivide an increasing effective clopen exhaustion. The table need only
    certify enough strict comparisons, with a successful entry in each row. -/
theorem split_bans (b : Tape) (U : Set Tape) (H : ℕ → ClopenCode)
    (D : ℕ → ℕ → ClopenCode) (T : ℕ → ℕ → ℕ)
    (hU : (⋃ i, (H i).carrier) = U) (hm : Monotone (fun i => (H i).carrier))
    (hmass : fairHaar U ≤ ENNReal.ofReal (1/2))
    (hd : ∀ i j, i ≤ j → (D i j).carrier = (H j).carrier \ (H i).carrier)
    (hrH : ActualTotalRecursiveIn (tapeOracle b) (fun i => Encodable.encode (H i)))
    (hrD : ActualTotalRecursiveIn (tapeOracle b)
      (fun p => Encodable.encode (D p.unpair.1 p.unpair.2)))
    (hrT : ActualTotalRecursiveIn (tapeOracle b) (fun p => T p.unpair.1 p.unpair.2))
    (hsound : ∀ n i, T n i = 0 → fairHaar (U \ (H i).carrier) < cap (3/4) (1/8) (n+1))
    (hlive : ∀ n, ∃ i, T n i = 0) :
    ∃ B : ℕ → ClopenCode, (∀ n, fairHaar (B n).carrier ≤ cap (3/4) (1/8) n) ∧
      ActualTotalRecursiveIn (tapeOracle b) (fun n => Encodable.encode (B n)) ∧
      (⋃ n, (B n).carrier) = U := by
  let k (n : ℕ) := Nat.find (hlive n)
  let s := splitStage k
  have hrs : ActualTotalRecursiveIn (tapeOracle b) s :=
    splitStage_recursive (least_witness_recursive T hrT hlive)
  have grow (n : ℕ) : s n < s (n+1) :=
    Nat.lt_of_succ_le (le_max_left (s n+1) (k (n+1)))
  have bound (n : ℕ) : n ≤ s n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (grow n))
  have waitFor (n : ℕ) : k n ≤ s n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have sub (n : ℕ) : (H n).carrier ⊆ U := by
    rw [← hU]
    exact subset_iUnion (fun i => (H i).carrier) n
  let B : ℕ → ClopenCode
    | 0 => H (s 0)
    | n+1 => D (s n) (s (n+1))
  have diff (n : ℕ) : (B (n+1)).carrier = (H (s (n+1))).carrier \ (H (s n)).carrier :=
    hd _ _ (grow n).le
  refine ⟨B, ?_, ?_, ?_⟩
  · rintro (_ | n)
    · refine ((measure_mono (sub (s 0))).trans hmass).trans ?_
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · rw [diff]
      refine (measure_mono ?_).trans (hsound n (k n) (Nat.find_spec (hlive n))).le
      intro y hy
      exact ⟨sub _ hy.1, fun hk => hy.2 (hm (waitFor n) hk)⟩
  · have hc : ActualTotalRecursiveIn (tapeOracle b)
        (fun n => Encodable.encode (D (s n) (s (n+1)))) := by
      have hh := ActualTotalRecursiveIn.comp hrD (.pair hrs (.comp hrs .succ))
      simpa only [Function.comp_def, Nat.unpair_pair] using hh
    have hh := ActualTotalRecursiveIn.branchZero .id (.comp hrH hrs) (.comp hc .pred)
    convert hh using 1
    funext n
    cases n <;> simp [B]
  · apply Subset.antisymm
    · refine iUnion_subset fun n => ?_
      cases n with
      | zero => exact sub (s 0)
      | succ n => rw [diff]; exact sdiff_subset.trans (sub _)
    · have cover (n : ℕ) : (H (s n)).carrier ⊆ ⋃ i, (B i).carrier := by
        induction n with
        | zero => exact subset_iUnion (fun i => (B i).carrier) 0
        | succ n ih =>
          intro y hy
          by_cases hi : y ∈ (H (s n)).carrier
          · exact ih hi
          · exact mem_iUnion.mpr ⟨n+1, (diff n).symm ▸
              (show y ∈ (H (s (n+1))).carrier \ (H (s n)).carrier from ⟨hy, hi⟩)⟩
      rw [← hU]
      exact iUnion_subset fun n => (hm (bound n)).trans (cover n)

end InvariantsUniversality.Chapter8.YuRawCone8114
