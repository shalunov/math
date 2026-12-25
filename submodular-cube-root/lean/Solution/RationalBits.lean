import Solution.RationalTrain
import Solution.UpdateCost
import Solution.OuterCost

/-! Rational width of each returned atom and every accumulator used in
    prediction. The scale multiplier is an original input label. -/
open Finset
namespace Cube.Fit.Bounded.Rational
open Coin
variable {b m N : ℕ} {V : Type} [DecidableEq V] [Fintype V]

def outputWidth (b n m : ℕ) := b + Project.stepWidth (dataMax n m) m (callsMax n m) + 1
def amountWidth (b n m : ℕ) := m * callsMax n m * (outputWidth b n m + 1)
def predictionWidth (b n m : ℕ) := amountWidth b n m + (7 + dataMax n m + 1) + 1

lemma computeBlock_bits (vs : List V) (B : Finset (Fin m)) (A : Fin m → Finset V)
    (y : Fin m → ℕ) (hN : N ≤ 10 + m*(11+m)) (hy : ∀ i, y i ≤ 2^N) :
    ∀ e ∈ computeBlock vs B A y N,
      Small (Project.stepWidth (dataMax (Fintype.card V) m) m (callsMax (Fintype.card V) m)) e.2 := by
  have hm : Fintype.card ↥B ≤ m := by
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans (Fintype.card_fin m).le
  have hw := label_width (n:=Fintype.card V) (fun i : ↥B => y i.val) hN (fun i => hy i.val)
  have hk := factor_bits (m:=m) V le_rfl
  unfold computeBlock solveBlock
  exact Project.atom_bits hw hk hm (calls_max V ↥B le_rfl hm) _ _

/-- This needs only bounded input labels. The sample may be inconsistent. -/
theorem output_bits (vs : List V) (s : Sample V m) (h : ∀ i, Coin.Small b (s i).2) :
    ∀ e ∈ train vs s, Coin.Small (outputWidth b (Fintype.card V) m) e.2 := by
  let A := fun i => (s i).1
  let v := fun i => (s i).2
  let rows := List.finRange m
  let n := Round.count v
  let L := Round.key v rows n
  let y := Round.code v rows n
  have hn : n ≤ m := (card_le_univ _).trans (Fintype.card_fin m).le
  have hu : Round.bits n ≤ 10 + m*(11+m) := input_bits hn le_rfl
  have numbers (i) : y i ≤ 2^Round.bits n := by
    by_cases hi : 0 < v i
    · exact (Round.ceiling_spec v rows le_rfl i hi).2.2
    · simp [y,Round.code,Round.rounded,hi]
  have key_small (z : ℚ) (hz : z ∈ (groups v L).sort (· ≤ ·)) : Small b z := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ((mem_sort _).mp hz)
    obtain ⟨j,eq⟩ := Round.iterate_origin v (1000*n) rows n i
    change Small b (Round.iterate v (1000*n) rows n (v i)).out
    rw [eq]
    exact h j
  intro e he
  change e ∈ combine ((groups v L).sort (· ≤ ·)) (solveGroup vs A v L y (Round.bits n)) at he
  obtain ⟨z,hz,hz'⟩ := List.mem_flatMap.mp he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz'
  exact (key_small z hz).mul (computeBlock_bits vs (members v L z)
    (fun i => A i \ discard A v L z) y hu numbers a ha)

omit [Fintype V] in
lemma partial_amount (l : List (Finset V × ℚ)) (T : Finset V) (h : ∀ e ∈ l, Small b e.2) :
    Small (l.length * (b+1)) (amount l T) := by
  induction l with
  | nil => simp [amount,small0]
  | cons a l ih =>
    have hu : Small b (if (T ∩ a.1).Nonempty then a.2 else 0) := by
      split
      · exact h a (List.mem_cons.mpr (.inl rfl))
      · exact small0
    have ht := ih (fun e he => h e (List.mem_cons.mpr (.inr he)))
    change Small ((l.length+1)*(b+1)) ((if (T ∩ a.1).Nonempty then a.2 else 0)+amount l T)
    exact (hu.add ht).mono (by rw [Nat.add_mul,one_mul];omega)

lemma count_bound (vs : List V) (s : Sample V m) :
    (train vs s).length ≤ m * callsMax (Fintype.card V) m := by
  have hc := calls_max V (Fin m) le_rfl (Fintype.card_fin m).le
  rw [Fintype.card_fin] at hc
  exact (train_length vs s).trans (Nat.mul_le_mul_left _ hc)

/-- Prefixes include empty and complete scans, even with duplicate atoms. -/
theorem prefix_bits (vs : List V) (s : Sample V m) (h : ∀ i, Small b (s i).2)
    (T : Finset V) (k : ℕ) :
    Small (amountWidth b (Fintype.card V) m) (amount ((train vs s).take k) T) := by
  have e : ((train vs s).take k).length ≤ (train vs s).length := by simp
  exact (partial_amount _ T (fun a ha => output_bits vs s h a (List.mem_of_mem_take ha))).mono
    (Nat.mul_le_mul_right _ (e.trans (count_bound vs s)))

theorem prediction_bits (vs : List V) (s : Sample V m) (h : ∀ i, Small b (s i).2)
    (T : Finset V) :
    Small (predictionWidth b (Fintype.card V) m) (predict (train vs s) T) := by
  have a := (partial_amount _ T (output_bits vs s h)).mono
    (Nat.mul_le_mul_right _ (count_bound vs s))
  have h99 : Small 7 99 := by unfold Coin.Small; decide +kernel
  exact a.div (h99.mul (factor_bits (m:=m) V le_rfl))

end Cube.Fit.Bounded.Rational

