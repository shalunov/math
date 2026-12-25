import Solution.Execution
import Solution.RationalBits

/-! # Exact sample fitting and learning with explicit time bounds

The exact-real model charges scalar arithmetic and comparisons and the
finite table operations described in Front, MatrixCost, OracleCost and
UpdateCost. In the bit model the same schedule is charged at a uniform
rational-register width. The front end, the normalized search, separation,
the projected outer loop and the answer all have separate width bounds.
Counters use nonnegative binary integers. -/
open Finset Cube.Stat
namespace Cube.Fit.Bounded
variable {V : Type} [DecidableEq V] [Fintype V] {m a b : ℕ}
  {vs : List V} {ε η : ℝ} {f : Finset V → ℝ}

theorem sample_fit (nv : vs.Nodup) (hv : ∀ i, i ∈ vs) (hn : 0 < Fintype.card V)
    (hf : Target f) (A : Fin m → Finset V) :
    let s := observations f A
    let w := (train vs s).combine s
    (∀ E, 0 ≤ w E) ∧
    (∀ j, f (A j) ≤ coverage w (A j) ∧ coverage w (A j) ≤ 81*kappa V*f (A j)) ∧
    (∀ T, evalAtoms (sparse vs s) T = coverage w T) ∧
    work vs s ≤ timeMax (Fintype.card V) m := by
  have h := empirical nv hv hn hf A
  refine ⟨h.1,h.2,?_,(exact_real_time nv _).2.1⟩
  intro T
  simp only [sparse,combine_sorted]
  rfl

theorem real_learner (nv : vs.Nodup) (hv : ∀ i, i ∈ vs)
    (hn : 0 < Fintype.card V) (hf : Target f) (μ : Law (Finset V))
    (ep : 0 < ε) (e1 : ε < 1) (up : 0 < η) (u1 : η < 1)
    (ha : rounds ε a) (hm : samples (Fintype.card V) ε η a ≤ m) :
    (∀ s : Sample V m, AllBlocks vs s ∧ work vs s ≤ timeMax (Fintype.card V) m ∧
      (sparse vs s).length ≤ m * callsMax (Fintype.card V) m) ∧
    ((μ.iid m).mean fun A => bit (ε < μ.mass (outside f
      (sparsePredict (sparse vs (observations f A))) (kappa V)))) ≤ η :=
  ⟨exact_real_time nv, sparse_generalizes nv hv hn hf μ ep e1 up u1 ha hm⟩

namespace Rational

/-- One sign, at least one numerator bit and one denominator bit per label. -/
def labelBits (s : Sample V m) :=
  ∑ i, ((s i).2.num.natAbs.log2 + (s i).2.den.log2 + 3)
def sampleBits (s : Sample V m) := labelBits s + m * Fintype.card V

omit [DecidableEq V] in
lemma small_sample (s : Sample V m) (i : Fin m) : Coin.Small (sampleBits s) (s i).2 := by
  have h : (s i).2.num.natAbs.log2 + (s i).2.den.log2 + 3 ≤ sampleBits s :=
    (single_le_sum (s:=univ) (f:=fun j => (s j).2.num.natAbs.log2 + (s j).2.den.log2 + 3)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_add_right ..)
  exact ⟨(Nat.lt_log2_self (n:=(s i).2.num.natAbs)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.lt_log2_self (n:=(s i).2.den)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))⟩

omit [DecidableEq V] in
lemma length_le (s : Sample V m) : m ≤ sampleBits s := by
  have h : (∑ _i : Fin m, (1:ℕ)) ≤ labelBits s := sum_le_sum (fun _ _ => by omega)
  simpa using h.trans (show labelBits s ≤ sampleBits s from Nat.le_add_right ..)

/-- Padded registers. Comparisons reserve two operand widths. The index
allowance also covers table sizes, iteration counters and output offsets. -/
def registerWidth (b n m : ℕ) :=
  b + n + m + 1000 + timeMax n m + Round.bitWidth b m + predictionWidth b n m +
  Project.stepWidth (dataMax n m) m (callsMax n m) + testWidth n m +
  OracleCost.widthBound (testWidth n m) n m + Norm.maxK n m + Norm.maxSteps n m

def bitMax (b n m : ℕ) := timeMax n m * Coin.tariff (2 * registerWidth b n m)

/-- The rational program follows the same comparisons under the embedding
into the reals. We use the trace on the embedding for accounting, and
execute train and predict entirely on rationals. -/
noncomputable def bitWork (b : ℕ) (vs : List V) (s : Sample V m) :=
  work vs (liftSample s) * Coin.tariff (2 * registerWidth b (Fintype.card V) m)

structure Widths (b : ℕ) (vs : List V) (s : Sample V m) : Prop where
  raw : ∀ i, Coin.Small b (s i).2
  front : ∀ i, Round.processOK (Round.bitWidth b m) (fun j => (s j).2)
    (List.finRange m) (Round.count (fun j => (s j).2)) i
  loops : AllBlocks vs (liftSample s)
  emit : ∀ e ∈ train vs s, Coin.Small (outputWidth b (Fintype.card V) m) e.2
  sums : ∀ T r, Coin.Small (amountWidth b (Fintype.card V) m) (amount ((train vs s).take r) T)
  answer : ∀ T, Coin.Small (predictionWidth b (Fintype.card V) m) (predict (train vs s) T)

theorem bit_time (nv : vs.Nodup) (s : Sample V m) (h : ∀ i, Coin.Small b (s i).2) :
    Widths b vs s ∧ bitWork b vs s ≤ bitMax b (Fintype.card V) m := by
  have t := exact_real_time nv (liftSample s)
  have c : Round.count (fun i => (s i).2) ≤ m :=
    (card_le_univ _).trans (Fintype.card_fin m).le
  exact ⟨⟨h,fun i => Round.process_width h (List.finRange m) i c,t.1,output_bits vs s h,
    prefix_bits vs s h,prediction_bits vs s h⟩,Nat.mul_le_mul_right _ t.2.1⟩

theorem encoded_time (nv : vs.Nodup) (s : Sample V m) :
    m ≤ sampleBits s ∧ Widths (sampleBits s) vs s ∧
    bitWork (sampleBits s) vs s ≤ bitMax (sampleBits s) (Fintype.card V) m :=
  ⟨length_le s,bit_time nv s (small_sample s)⟩

theorem sample_fit (nv : vs.Nodup) (hv : ∀ i, i ∈ vs) (hn : 0 < Fintype.card V)
    (hf : Target f) (s : Sample V m) (lab : ∀ i, ((s i).2:ℝ) = f (s i).1) :
    let w := (Bounded.train vs (liftSample s)).combine (liftSample s)
    Stat.fits f (kappa V) (fun j => (s j).1) w ∧
    (∀ T, (amount (train vs s) T:ℝ) = coverage w T) ∧
    bitWork (sampleBits s) vs s ≤ bitMax (sampleBits s) (Fintype.card V) m := by
  have e : liftSample s = observations f (fun i => (s i).1) := by
    funext i; simp [liftSample,observations,lab]
  refine ⟨?_,?_,(encoded_time nv s).2.2⟩
  · rw [e]
    exact empirical nv hv hn hf _
  · intro T
    rw [amount_eq,train_eq]
    simp only [sparse,combine_sorted]
    rfl

theorem learner {u : Finset V → ℚ} (nv : vs.Nodup) (hv : ∀ i, i ∈ vs)
    (hn : 0 < Fintype.card V) (hf : Target (fun T => (u T:ℝ))) (μ : Law (Finset V))
    (ep : 0 < ε) (e1 : ε < 1) (up : 0 < η) (u1 : η < 1)
    (ha : rounds ε a) (hm : samples (Fintype.card V) ε η a ≤ m) :
    (∀ s : Sample V m, Widths (sampleBits s) vs s ∧
      bitWork (sampleBits s) vs s ≤ bitMax (sampleBits s) (Fintype.card V) m) ∧
    ((μ.iid m).mean fun A => bit (ε < μ.mass (outside (fun T => (u T:ℝ))
      (fun T => (predict (train vs (fun j => (A j,u (A j)))) T : ℝ)) (kappa V)))) ≤ η := by
  refine ⟨fun s => (encoded_time nv s).2,?_⟩
  simp_rw [predict_eq]
  exact sparse_generalizes nv hv hn hf μ ep e1 up u1 ha hm
end Rational
end Cube.Fit.Bounded
