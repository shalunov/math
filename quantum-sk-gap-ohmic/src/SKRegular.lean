module
public import SKMomentGrid

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
open Matrix
variable {m : ℕ}

variable {β : ℝ} {c : ℝ → ℝ}

def damping (m : ℕ) : ℝ := 1/((m:ℝ)+1)^2
def regular (β : ℝ) (c : ℝ → ℝ) (m j : ℕ) : ℝ :=
  meshValues β c m j + damping m * seedSeq m j

theorem regular_quadrature (hb : 0 < β) (h : HankelPositive β c) (m : ℕ) :
    ∃ w d : Fin (m+1) → ℝ, (∀ k, 0 ≤ w k) ∧ (∀ k, 0 < d k) ∧
      ∀ j ≤ oddN m, regular β c m j = ∑ k, w k * d k ^ j := by
  have p (s : ℕ) (hs : s ≤ 1) : (momentBlock m (regular β c m) s).PosDef :=
    PosDef.posSemidef_add (shift_positive hb h m hs)
      ((seed_strict m s).smul (show 0 < damping m by unfold damping;positivity))
  exact strict_quadrature (p 0 (by decide)) (p 1 le_rfl)

theorem seed_error (m j : ℕ) : damping m * seedSeq m j ∈ Icc 0 (1/((m:ℝ)+1)) := by
  have p : 0 < damping m := by unfold damping;positivity
  have h (i : Fin (m+1)) : seed i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold seed;positivity, (div_le_one (by positivity)).mpr (by simp)⟩
  refine ⟨mul_nonneg p.le (sum_nonneg fun i _ => pow_nonneg (h i).1 _),?_⟩
  have b : seedSeq m j ≤ ∑ _i : Fin (m+1), (1:ℝ) :=
    sum_le_sum fun i _ => pow_le_one₀ (h i).1 (h i).2
  refine (mul_le_mul_of_nonneg_left b p.le).trans_eq ?_
  simp [damping]
  field_simp

theorem regular_tendsto (β : ℝ) (hc : Continuous c) {j : ℕ → ℕ} {x : ℝ}
    (hj : Tendsto (fun m => frac m (j m)) atTop (𝓝 x)) :
    Tendsto (fun m => regular β c m (j m)) atTop (𝓝 (c (β*x))) := by
  have t : Tendsto (fun m : ℕ => 1/((m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun i : ℕ => show (i:ℝ) ≤ i+1 by simp) tendsto_natCast_atTop_atTop)
  have p := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun m => (seed_error m (j m)).1) (fun m => (seed_error m (j m)).2)
  simpa only [add_zero,Function.comp_def,regular,meshValues] using (hc.continuousAt.tendsto.comp (hj.const_mul β)).add p

theorem frac_zero (m : ℕ) : frac m 0 = 0 := by simp [frac]
theorem frac_full (m : ℕ) : frac m (oddN m) = 1 := div_self (odd_pos m).ne'

theorem frac_diff {j : ℕ} (h : j ≤ oddN m) : frac m (oddN m-j) = 1-frac m j := by
  rw [frac,Nat.cast_sub h,sub_div,div_self (odd_pos m).ne',frac]

theorem frac_seq {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ j : ℕ → ℕ, (∀ m, j m ≤ oddN m) ∧ Tendsto (fun m => frac m (j m)) atTop (𝓝 x) := by
  let j := fun m => ⌊x*(oddN m:ℝ)⌋₊
  have l (m : ℕ) : (j m:ℝ) ≤ x*(oddN m:ℝ) := Nat.floor_le (mul_nonneg hx.1 (odd_pos m).le)
  refine ⟨j,fun m => Nat.cast_le.mp ((l m).trans (mul_le_of_le_one_left (odd_pos m).le hx.2)),?_⟩
  have g : Tendsto (fun m : ℕ => (oddN m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun m => show m ≤ oddN m by
      unfold oddN;omega) tendsto_id)
  have t := (tendsto_const_nhds (x := x) (f := (atTop : Filter ℕ))).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop g)
  rw [sub_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds ?_
    (fun m => (div_le_iff₀ (odd_pos m)).mpr (l m))
  intro m
  change x-1/(oddN m:ℝ) ≤ (j m:ℝ)/(oddN m:ℝ)
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (odd_pos m)]
  exact (Nat.lt_floor_add_one _).le

-- REPORTS
end SK
end
end
#check SK.regular_quadrature
#print axioms SK.regular_quadrature
#check SK.seed_error
#print axioms SK.seed_error
#check SK.regular_tendsto
#print axioms SK.regular_tendsto
#check SK.frac_zero
#print axioms SK.frac_zero
#check SK.frac_full
#print axioms SK.frac_full
#check SK.frac_diff
#print axioms SK.frac_diff
#check SK.frac_seq
#print axioms SK.frac_seq
