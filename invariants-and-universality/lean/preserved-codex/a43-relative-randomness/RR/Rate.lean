import RR.Energy
import RR.Quantize
import RR.Reverse
open MeasureTheory Filter RR.Generators RR.Fourier RR.Prune RR.Transport
open scoped Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
namespace RR.Process
noncomputable section
variable {I : Type} [Fintype I] {m : ℕ} [NeZero m] (P : Process I m)
theorem card_pos (P : Process I m) : 0 < Fintype.card I := by rw [P.degree]; exact Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne m))
omit [NeZero m] in
theorem q_next (n : ℕ) (v : Tape) :
    P.q (n+1) v = if v ∈ P.B then 8*avg P.T (P.q n) v else 0 := by
  rw [q,avg,P.degree]
  push_cast
  split
  · field_simp
  rfl

theorem q_bound (n : ℕ) : Bound ↑((8:ℕ)^n) (P.q n) := by
  induction n with
  | zero =>
    refine ⟨P.q_meas _,fun x => ⟨P.q_pos _ _,?_⟩⟩
    rw [q]; split <;> norm_num
  | succ n ih =>
    refine ⟨P.q_meas _,fun x => ⟨P.q_pos _ _,?_⟩⟩
    rw [P.q_next]
    split
    · have q := ((ih.average P.shift P.card_pos).2 x).2
      push_cast at q ⊢
      rw [pow_succ]
      linarith
    positivity

theorem contraction (l : Expands P.T) (n : ℕ) :
    second (P.q (n+1)) ≤ (1/16)*second (P.q n) := by
  let c := mean (P.q n)
  let Z := avg P.T (P.q n)
  have a := P.q_bound n
  have b := a.average P.shift P.card_pos
  have z (x : Tape) (hx : x ∉ P.B) : P.q n x = 0 := by
    cases n <;> rw [q,ite_eq_right hx]
  have s : 256*c^2 ≤ second (P.q n) := small_mean a P.bad P.small z
  have g : energyAt Z c ≤ (1/65536)*second (P.q n) :=
    (l a).trans (mul_le_mul_of_nonneg_left (var_le a) (by norm_num))
  have t : second (P.q (n+1)) ≤
      ∫ x, 128*(Z x-c)^2 + P.B.indicator (fun _ => 128*c^2) x ∂fairHaar := by
    apply integral_mono (P.q_bound (n+1)).sq.int
      (((b.centered a.bounds).int.const_mul _).add ((integrable_const _).indicator P.bad))
    intro x
    change (P.q (n+1) x)^2 ≤ 128*(Z x-c)^2 + P.B.indicator (fun _ => 128*c^2) x
    rw [P.q_next]
    by_cases w : x ∈ P.B
    · rw [ite_eq_left w,Set.indicator_of_mem w]
      change (8*Z x)^2 ≤ _
      nlinarith [sq_nonneg (Z x - 2*c)]
    rw [ite_eq_right w,Set.indicator_of_notMem w]
    nlinarith [sq_nonneg (Z x-c)]
  rw [integral_add ((b.centered a.bounds).int.const_mul _) ((integrable_const _).indicator P.bad),
    integral_const_mul,integral_indicator P.bad,setIntegral_const,smul_eq_mul] at t
  change _ ≤ 128*energyAt Z c + fairHaar.real P.B*(128*c^2) at t
  linarith [mul_le_mul_of_nonneg_right P.small (sq_nonneg c),sq_nonneg c]

theorem error_decay (l : Expands P.T) (n : ℕ) :
    second (P.q n) ≤ (1/16)^n := by
  induction n with
  | zero =>
    have b : (∫ _ : Tape, (1:ℝ) ∂fairHaar) = 1 := by simp
    rw [pow_zero,← b]
    apply integral_mono (P.q_bound 0).sq.int (integrable_const _)
    intro x
    change (P.q 0 x)^2 ≤ 1
    rw [q]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ']
    exact (P.contraction l n).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

def obsAt (j : ℕ) := (block j).indicator (P.likelihood (out j))
theorem obs_bound (j : ℕ) : Bound ↑(1:ℕ) (P.obsAt j) := by
  rw [Nat.cast_one]
  refine ⟨(P.likelihood_meas _).indicator (Cells.cell_meas _ _),fun x => ?_⟩
  unfold obsAt
  by_cases h : x ∈ block j
  · rw [Set.indicator_of_mem h]; exact P.likelihood_bound _ _
  simp [Set.indicator_of_notMem h]
omit [NeZero m] in
theorem obs_mean (j : ℕ) : mean (P.obsAt j) = P.moment j := by
  rw [mean,obsAt,block,integral_indicator (Cells.cell_meas _ _)]
  rfl
theorem observation_decay (l : Expands P.T) (n j : ℕ) :
    energyAt (iterate P.T (P.obsAt j) n) (P.moment j) ≤ (1/16)^n := by
  have b := P.obs_bound j
  rw [← P.obs_mean]
  apply (mix b P.shift P.card_pos l n).trans
  apply mul_le_of_le_one_right (by positivity)
  apply (var_le b).trans
  have h : second (P.obsAt j) ≤ ((1:ℕ):ℝ)^2 := b.sq.bounds.2
  simpa using h

def estimate (v : Tape) (Y : Record) (j n : ℕ) :=
  iterate (fun i g => i::g)
    (fun g => (block j).indicator (fun _ => (P.sim Y n g).real (question (out j))) (walk P.T g v))
    n []

def envelope (n j : ℕ) (v : Tape) :=
  iterate P.T (P.q n) n v + |iterate P.T (P.obsAt j) n v - P.moment j|

omit [NeZero m] in
theorem walk_bound {A : List I → ℝ} {D C : Tape → ℝ} (v : Tape)
    (a : ∀ g, |A g - D (walk P.T g v)| ≤ C (walk P.T g v)) (n : ℕ) (g : List I) :
    |iterate (fun i w => i::w) A n g - iterate P.T D n (walk P.T g v)| ≤
      iterate P.T C n (walk P.T g v) := by
  induction n generalizing g with
  | zero => exact a g
  | succ n ih =>
    simp only [iterate,avg,← sub_div,← Finset.sum_sub_distrib,abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ih (i::g))) (Nat.cast_nonneg _)

theorem estimate_bound {W : Record → Record} (w : P.Reads W) {v : Tape} (a : v ∉ P.B)
    (n j : ℕ) : |P.estimate v (W (P.H v)) j n - P.moment j| ≤ P.envelope n j v := by
  refine (abs_sub_le _ (iterate P.T (P.obsAt j) n v) _).trans (add_le_add_left ?_ _)
  unfold estimate
  apply P.walk_bound (g:=[]) (v:=v) (n:=n) (C:=P.q n) (D:=P.obsAt j)
  intro g
  unfold obsAt
  by_cases b : walk P.T g v ∈ block j
  · rw [Set.indicator_of_mem b,Set.indicator_of_mem b]
    exact P.sim_bound w a n g (open_question _)
  rw [Set.indicator_of_notMem b,Set.indicator_of_notMem b,sub_self,abs_zero]
  exact P.q_pos _ _

theorem actual_expansion {k : ℕ} (Q : Process (Letter k) (2^15)) (t : Q.T = action false) :
    Expands Q.T := by
  intro M f b
  rw [t]
  have u := Q.card_pos
  have h := spectral_bounded false u b
  unfold Gap at h
  have e : (4:ℝ) / (Fintype.card (Letter k) : ℝ) = 1/65536 := by rw [Q.degree]; norm_num
  rwa [e] at h
end
end RR.Process
