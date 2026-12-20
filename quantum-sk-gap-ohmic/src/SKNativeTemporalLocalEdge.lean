module
public import SKCurrentIsingExpansion
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ENNReal Classical BigOperators
namespace SKCold.Temporal
open SK.RandomCurrent

def countFor (p : Bool) (n : ℕ) : ℕ := 2*n+p.toNat

def weightFor (J : ℝ) (p : Bool) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (edgeWeight J (countFor p n))

def edgePair (J : ℝ) (a b : Bool) (p : ℕ×ℕ) : ℝ≥0∞ :=
  weightFor J a p.1*weightFor J b p.2

def edgeOpen (a b : Bool) (p : ℕ×ℕ) : Prop :=
  0<countFor a p.1+countFor b p.2

theorem weightFor_total {J : ℝ} (hJ : 0≤J) (a : Bool) :
    (∑' n,weightFor J a n)=ENNReal.ofReal (if a then Real.sinh J else Real.cosh J) := by
  have hn (k : ℕ) : 0≤edgeWeight J k := by unfold edgeWeight; positivity
  cases a
  · change (∑' n,ENNReal.ofReal (edgeWeight J (2*n+0)))=ENNReal.ofReal (Real.cosh J)
    simp only [add_zero]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>hn (2*n)) (Real.hasSum_cosh J).summable,parity_even_series]
  · change (∑' n,ENNReal.ofReal (edgeWeight J (2*n+1)))=ENNReal.ofReal (Real.sinh J)
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>hn (2*n+1)) (Real.hasSum_sinh J).summable,parity_odd_series]

theorem edgePair_total {J : ℝ} (hJ : 0≤J) (a b : Bool) :
    (∑' p,edgePair J a b p)=ENNReal.ofReal (if a then Real.sinh J else Real.cosh J)*
      ENNReal.ofReal (if b then Real.sinh J else Real.cosh J) := by
  unfold edgePair
  rw [ENNReal.tsum_prod (f:=fun u v=>weightFor J a u*weightFor J b v)]
  simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,weightFor_total hJ]

theorem edgePair_lt_top {J : ℝ} (hJ : 0≤J) (a b : Bool) : (∑' p,edgePair J a b p)≠⊤ := by
  rw [edgePair_total hJ]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- Conditional on both parity bits, the union occupies the edge
with probability at least tanh(J)^2, expressed before division even
for zero-mass odd sectors. At even/even the inequality is equality. -/
theorem edgePair_open_lower {J : ℝ} (hJ : 0≤J) (a b : Bool) :
    ENNReal.ofReal (Real.tanh J^2)*(∑' p,edgePair J a b p)≤
      ∑' p,if edgeOpen a b p then edgePair J a b p else 0 := by
  have hc := Real.cosh_pos J
  have hs := Real.cosh_sq_sub_sinh_sq J
  have hq : Real.tanh J^2≤1 := by
    rw [Real.tanh_eq_sinh_div_cosh,div_pow]
    exact (div_le_one (sq_pos_of_pos hc)).mpr (by linarith)
  have all_pos (h : ∀ p,edgeOpen a b p) :
      ENNReal.ofReal (Real.tanh J^2)*(∑' p,edgePair J a b p)≤
        ∑' p,if edgeOpen a b p then edgePair J a b p else 0 := by
    simp only [if_pos (h _)]
    exact mul_le_of_le_one_left' (by simpa using ENNReal.ofReal_le_ofReal hq)
  cases a <;> cases b
  · have he (p : ℕ×ℕ) : edgeOpen false false p ↔ p≠(0,0) := by
      rcases p with ⟨u,v⟩
      cases u <;> cases v <;> simp [edgeOpen,countFor]
    have h0 : edgePair J false false (0,0)=1 := by simp [edgePair,weightFor,countFor,edgeWeight]
    have ht := ENNReal.tsum_eq_add_tsum_ite (f:=edgePair J false false) (0,0)
    have htm : (∑' p,edgePair J false false p)=ENNReal.ofReal (Real.cosh J^2) := by
      rw [edgePair_total hJ]
      simp only [Bool.false_eq_true,if_false,pow_two,ENNReal.ofReal_mul hc.le]
    have hp : (∑' p,if edgeOpen false false p then edgePair J false false p else 0)=
        ENNReal.ofReal (Real.sinh J^2) := by
      have hh : ENNReal.ofReal (Real.cosh J^2)=1+
          (∑' p,if edgeOpen false false p then edgePair J false false p else 0) := by
        rw [←htm,ht,h0]
        congr 1
        apply tsum_congr
        intro p
        by_cases hp : p=(0,0) <;> simp [he,hp]
      have hcc : ENNReal.ofReal (Real.cosh J^2)=1+ENNReal.ofReal (Real.sinh J^2) := by
        rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
        congr 1
        linarith
      have hr := hh.symm.trans hcc
      exact (ENNReal.add_right_inj (show (1:ℝ≥0∞)≠⊤ by simp)).mp hr
    rw [htm,hp,←ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.tanh_eq_sinh_div_cosh,div_pow,div_mul_cancel₀ _ (sq_pos_of_pos hc).ne']
  · apply all_pos
    intro p
    simp only [edgeOpen,countFor,Bool.toNat_false,Bool.toNat_true]
    omega
  · apply all_pos
    intro p
    simp only [edgeOpen,countFor,Bool.toNat_false,Bool.toNat_true]
    omega
  · apply all_pos
    intro p
    simp only [edgeOpen,countFor,Bool.toNat_true]
    omega

end SKCold.Temporal
end
#print axioms SKCold.Temporal.weightFor_total
#print axioms SKCold.Temporal.edgePair_total
#print axioms SKCold.Temporal.edgePair_open_lower
