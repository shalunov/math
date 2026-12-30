import FirstJump.Coding.Fresh

/-! Conditional signed changes and their deterministic state sum. -/
open Filter MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
noncomputable section
namespace FirstJump.Coding

def changeAt (S : Schedule) (d : ℕ) (F : Cantor → ℝ) (E : State) :=
  avg (fun w => F (child d E ((S d).pick w)) - F E.1)

theorem changeAt_ae (H : Field) (S : Schedule) (n d : ℕ) :
    ∀ᵐ p ∂ν, ∀ E ∈ states S d,
      changeAt S d (fun v => H n v p) E = delta H d (S d) n E p := by
  exact (eventually_all_finset _).mpr fun E _ =>
    (delta_ae H d (S d) n E).mono fun _ hp => hp.symm

theorem changeAt_integral (H : Field) (S : Schedule) (n d : ℕ) (E : State) :
    (∫ p, |changeAt S d (fun v => H n v p) E| ∂ν) = drift H S n d E :=
  integral_congr_ae ((delta_ae H d (S d) n E).mono fun _ h => congrArg abs h.symm)

theorem Good.changeAt_le {H : Field} {S : Schedule} (h : Good H S) (d n : ℕ) (hn : 1 ≤ n) :
    ∑ E ∈ states S d, (∫ p, |changeAt S d (fun v => H n v p) E| ∂ν) ≤ (1 / 2 : ℝ)^d := by
  simp_rw [changeAt_integral]
  exact h.drift_le d n hn

/-- The coded bits through the current depth have already been read.
The input and coefficient parameters are fixed while the sample tape varies. -/
def Known (S : Schedule) (d : ℕ) (c : Cantor → Cantor) : Prop :=
  ∀ t u, Agree (pos S d) t u → Agree (d+1) (c t) (c u)

theorem Known.state_reads {S : Schedule} {d : ℕ} {c : Cantor → Cantor} (hc : Known S d c) :
    Reads (pos S d) (fun t => state S d (c t, t)) :=
  fun t u a => state_eq (hc t u a) a

/-- Signed increments must be averaged before taking absolute values. -/
theorem conditional_change {S : Schedule} {d : ℕ} {c : Cantor → Cantor}
    (hc : Known S d c) {W : Cantor → ℝ} (hw : Reads (pos S d) W) (F : Cantor → ℝ) :
    (∫ t, W t * (F (stage S (d+1) (c t,t)) - F (stage S d (c t,t))) ∂fairHaar) =
    ∫ t, W t * changeAt S d F (state S d (c t,t)) ∂fairHaar := by
  let G := fun (t : Cantor) (w : Word (S d).width) =>
    W t * (F (child d (state S d (c t,t)) ((S d).pick w)) - F (state S d (c t,t)).1)
  have hg : Reads (pos S d) G := by
    intro t u a
    unfold G
    rw [hw t u a, state_eq (S := S) (hc t u a) a]
  simp_rw [stage_next S d]
  refine (fresh S d G hg).trans ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [G, changeAt, avg, smul_eq_mul, ← Finset.mul_sum]
  rw [mul_left_comm]

/-- Dropping each state indicator after conditioning. This pointwise
result can be used before integrating over the coefficient tape. -/
theorem conditional_change_le {S : Schedule} {d : ℕ} {c : Cantor → Cantor}
    (hc : Known S d c) {W : Cantor → ℝ} (hw : Reads (pos S d) W)
    (hw' : ∀ t, |W t| ≤ 1) (F : Cantor → ℝ) :
    |∫ t, W t * (F (stage S (d+1) (c t,t)) - F (stage S d (c t,t))) ∂fairHaar| ≤
      ∑ E ∈ states S d, |changeAt S d F E| := by
  rw [conditional_change hc hw, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ∑ E ∈ states S d, |changeAt S d F E|) ?_).trans_eq ?_
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_right (hw' t) (abs_nonneg _)).trans ?_
    rw [one_mul]
    exact Finset.single_le_sum (f := fun E => |changeAt S d F E|)
      (fun E _ => abs_nonneg _) (state_mem _ _ _)
  · simp

end FirstJump.Coding
