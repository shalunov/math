import RR.Gap
open Finset MeasureTheory Filter RR.Generators
open scoped Classical Topology
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.InvariantChoice.FiniteHead
namespace RR.Fourier
noncomputable section

def grid (M n : ℕ) (C : ℕ → Set Tape) (x : Tape) :=
  (∑ i ∈ range ((n+1)*M), tag (C i) x) / ((n:ℝ)+1)

theorem grid_bound (M n : ℕ) {C : ℕ → Set Tape} (h : ∀ i, MeasurableSet (C i)) :
    Bound M (grid M n C) := by
  refine ⟨(Finset.measurable_sum _ (fun i _ => Measurable.ite (h i)
    (measurable_const (a:=(1:ℝ))) (measurable_const (a:=(0:ℝ))))).div_const _,fun x => ?_⟩
  unfold grid tag
  rw [sum_boole]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have l := card_filter_le (range ((n+1)*M)) (fun i => x ∈ C i)
  rw [card_range] at l
  exact (Nat.cast_le.mpr l).trans (by push_cast; exact (mul_comm _ _).le)

theorem grid_gap {k : ℕ} (side : Bool) (u : 0 < Fintype.card (Letter k))
    (M n : ℕ) {C : ℕ → Set Tape} (h : ∀ i, MeasurableSet (C i)) :
    Gap (@action k side) (grid M n C) := by
  choose D y g _ using (fun i => approximants (h i))
  choose r p using y
  let A := fun l => grid M n (fun i => D i l)
  apply gap_limit (action_preserving side) u (F:=A)
    (fun l => grid_bound M n (fun i => (prefixDetermined_open (p i l)).measurableSet))
  · filter_upwards [ae_all_iff.mpr g] with x hx
    apply tendsto_const_nhds.congr'
    have v := eventually_all_finite (range ((n+1)*M)).finite_toSet
      |>.mpr (fun i _ => hx i)
    filter_upwards [v] with l hl
    exact congrArg (fun z : ℝ => z / ((n:ℝ)+1)) (sum_congr rfl fun i hi => by
      simp only [tag,hl i hi])
  intro l
  apply finite_gap side u (k:=(range ((n+1)*M)).sup (fun i => r i l))
  intro x y e
  unfold A grid
  congr 1
  apply sum_congr rfl
  intro i hi
  have a := p i l x y (fun j t => e j (t.trans_le (le_sup (f:=fun i => r i l) hi)))
  simp only [tag,a]

def levels (f : Tape → ℝ) (n i : ℕ) : Set Tape := {x | (i:ℝ)+1 ≤ ((n:ℝ)+1)*f x}

theorem rounded {f : Tape → ℝ} {M : ℕ} (h : Bound M f) (n : ℕ) (x : Tape) :
    grid M n (levels f n) x = (⌊((n:ℝ)+1)*f x⌋₊ : ℝ) / ((n:ℝ)+1) := by
  have l := (h.2 x).1
  let b := ((n:ℝ)+1)*f x
  have bp : 0 ≤ b := by unfold b; positivity
  have a : ⌊b⌋₊ ≤ (n+1)*M := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    refine (Nat.floor_le bp).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (h.2 x).2 (by positivity)
  have e : (range ((n+1)*M)).filter (fun i => x ∈ levels f n i) = range ⌊b⌋₊ := by
    ext i
    rw [Finset.mem_filter,mem_range,mem_range]
    change i < (n+1)*M ∧ (i:ℝ)+1 ≤ b ↔ _
    have w : (i:ℝ)+1 ≤ b ↔ i < ⌊b⌋₊ := by
      rw [Nat.lt_iff_add_one_le,Nat.le_floor_iff bp,Nat.cast_add,Nat.cast_one]
    rw [w,and_iff_right_of_imp (fun l => l.trans_le a)]
  unfold grid tag
  rw [sum_boole,e,card_range]

theorem spectral_bounded {k : ℕ} (side : Bool) (u : 0 < Fintype.card (Letter k))
    {M : ℕ} {f : Tape → ℝ} (h : Bound M f) : Gap (@action k side) f := by
  have t (n i : ℕ) : MeasurableSet (levels f n i) :=
    measurableSet_le measurable_const (measurable_const.mul h.1)
  apply gap_limit (action_preserving side) u (fun n => grid_bound M n (t n)) _
    (fun n => grid_gap side u M n (t n))
  filter_upwards with x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  have l := (h.2 x).1
  have v := Nat.floor_le (by positivity : 0 ≤ ((n:ℝ)+1)*f x)
  have y := Nat.lt_floor_add_one (((n:ℝ)+1)*f x)
  rw [rounded h, Real.norm_eq_abs, abs_le]
  constructor <;> field_simp <;> linarith

end
end RR.Fourier
