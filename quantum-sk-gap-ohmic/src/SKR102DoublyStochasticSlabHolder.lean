module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section


noncomputable section
open scoped ENNReal
namespace SK.PhysicalRenewal.Mehl

variable {I J : Type*}

/-- The two-sided normalization is exact. Using the mixed Parseval
overlap squares as P gives the two-slab thermal Hölder step before
identifying the time-dependent physical path measure. No truncation,
common eigenbasis, or commutativity is needed. -/
theorem r102_two_slab_doubly_stochastic_holder
    (P : I→J→ℝ≥0∞) (hrow : ∀ i, (∑' j,P i j)=1)
    (hcol : ∀ j, (∑' i,P i j)=1)
    (a : I→ℝ) (b : J→ℝ) (ha : ∀ i,0≤a i) (hb : ∀ j,0≤b j)
    (asum : Summable a) (bsum : Summable b)
    (apos : 0<∑' i,a i) (bpos : 0<∑' j,b j)
    {θ : ℝ} (hθ : θ∈Set.Icc (0:ℝ) 1) :
    (∑' i,∑' j,P i j*ENNReal.ofReal (a i^θ*b j^(1-θ))) ≤
      ENNReal.ofReal ((∑' i,a i)^θ*(∑' j,b j)^(1-θ)) := by
  let A := ∑' i,a i
  let B := ∑' j,b j
  let c := A^θ*B^(1-θ)
  let f := fun i=>a i/A
  let g := fun j=>b j/B
  let h := 1-θ
  have hc : 0≤c := mul_nonneg (Real.rpow_nonneg apos.le _) (Real.rpow_nonneg bpos.le _)
  have h0 : 0≤h := sub_nonneg.mpr hθ.2
  have hf (i : I) : 0≤f i := div_nonneg (ha i) apos.le
  have hg (j : J) : 0≤g j := div_nonneg (hb j) bpos.le
  have hF : (∑' i,ENNReal.ofReal (f i))=1 := by
    rw [←ENNReal.ofReal_tsum_of_nonneg hf (asum.div_const A),tsum_div_const]
    change ENNReal.ofReal (A/A)=1
    rw [div_self apos.ne',ENNReal.ofReal_one]
  have hG : (∑' j,ENNReal.ofReal (g j))=1 := by
    rw [←ENNReal.ofReal_tsum_of_nonneg hg (bsum.div_const B),tsum_div_const]
    change ENNReal.ofReal (B/B)=1
    rw [div_self bpos.ne',ENNReal.ofReal_one]
  have bound (i : I) (j : J) :
      a i^θ*b j^h≤c*(θ*f i+h*g j) := by
    have e₁ : a i=A*f i := by unfold f; rw [mul_div_left_comm,div_self apos.ne',mul_one]
    have e₂ : b j=B*g j := by unfold g; rw [mul_div_left_comm,div_self bpos.ne',mul_one]
    calc
      _ = c*(f i^θ*g j^h) := by
        rw [e₁,e₂,Real.mul_rpow apos.le (hf i),Real.mul_rpow bpos.le (hg j)]
        unfold c h
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.geom_mean_le_arith_mean2_weighted hθ.1 h0 (hf i) (hg j) (by unfold h; ring)) hc
  have sumF : (∑' i,∑' j,P i j*ENNReal.ofReal θ*ENNReal.ofReal (f i))=ENNReal.ofReal θ := by
    have e (i : I) : (∑' j,P i j*ENNReal.ofReal θ*ENNReal.ofReal (f i))=
        ENNReal.ofReal θ*ENNReal.ofReal (f i) := by
      rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_right,hrow,one_mul]
    simp_rw [e]
    rw [ENNReal.tsum_mul_left,hF,mul_one]
  have sumG : (∑' i,∑' j,P i j*ENNReal.ofReal h*ENNReal.ofReal (g j))=ENNReal.ofReal h := by
    rw [ENNReal.tsum_comm]
    have e (j : J) : (∑' i,P i j*ENNReal.ofReal h*ENNReal.ofReal (g j))=
        ENNReal.ofReal h*ENNReal.ofReal (g j) := by
      rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_right,hcol,one_mul]
    simp_rw [e]
    rw [ENNReal.tsum_mul_left,hG,mul_one]
  calc
    _ ≤ ∑' i,∑' j,ENNReal.ofReal c *
          (P i j*ENNReal.ofReal θ*ENNReal.ofReal (f i)+P i j*ENNReal.ofReal h*ENNReal.ofReal (g j)) := by
      apply ENNReal.tsum_le_tsum; intro i
      apply ENNReal.tsum_le_tsum; intro j
      refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (bound i j)) bot_le).trans_eq ?_
      rw [ENNReal.ofReal_mul hc,
        ENNReal.ofReal_add (mul_nonneg hθ.1 (hf i)) (mul_nonneg h0 (hg j)),
        ENNReal.ofReal_mul hθ.1,ENNReal.ofReal_mul h0]
      rw [mul_left_comm,mul_add (P i j)]
      simp only [mul_assoc]
    _ = ENNReal.ofReal c := by
      simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_add]
      rw [sumF,sumG,←ENNReal.ofReal_add hθ.1 h0,show θ+h=1 by unfold h; ring,
        ENNReal.ofReal_one,mul_one]

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_two_slab_doubly_stochastic_holder
