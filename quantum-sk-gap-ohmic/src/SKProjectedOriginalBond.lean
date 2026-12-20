module
public import SKProjectedConditional

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset ProbabilityTheory
open scoped Classical
namespace SK
namespace ProjectedOverlap

variable {ι P : Type} [Fintype ι] {n : ℕ}

/-- Project each individual trajectory, but keep the original ordered
n² disorder coordinates and the literal β/sqrt(2 n) normalization. -/
def projectedBond (β : ℝ) (φ : P→ι→ℝ) (e : Bond n) (x : Fin n→P) :=
  β/Real.sqrt (2*n)*(∑ u,φ (x e.1) u*φ (x e.2) u)

private theorem cross_sum (φ : P→ι→ℝ) (x y : Fin n→P) :
    (∑ e : Bond n,(∑ u,φ (x e.1) u*φ (x e.2) u)*(∑ v,φ (y e.1) v*φ (y e.2) v)) =
      gramSquare (fun i=>φ (x i)) φ y := by
  let H (e : Bond n) (z : ι×ι) :=
    (φ (x e.1) z.1*φ (x e.2) z.1)*(φ (y e.1) z.2*φ (y e.2) z.2)
  calc
    _ = ∑ e : Bond n,∑ z,H e z := by
      refine Finset.sum_congr rfl (fun e _=>?_ )
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rfl
    _ = ∑ z,∑ e : Bond n,H e z := Finset.sum_comm
    _ = _ := by
      unfold gramSquare
      refine Finset.sum_congr rfl (fun z _=>?_ )
      rw [Fintype.sum_prod_type,pow_two,Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by
        unfold H;ring))

theorem projected_bond_covariance (hn : 0<n) (β : ℝ) (φ : P→ι→ℝ) (x y : Fin n→P) :
    rowDot (projectedBond β φ) x y =
      (β^2/(2*n))*gramSquare (fun i=>φ (x i)) φ y := by
  let b := β/Real.sqrt (2*n)
  unfold rowDot
  change (∑ e : Bond n,(b*(∑ u,φ (x e.1) u*φ (x e.2) u))*
    (b*(∑ v,φ (y e.1) v*φ (y e.2) v))) = _
  have e (u v : ℝ) : (b*u)*(b*v)=b^2*(u*v) := by ring
  simp_rw [e,← Finset.mul_sum]
  rw [cross_sum]
  unfold b
  rw [div_pow,Real.sq_sqrt (by positivity)]

theorem projected_bond_tame [MeasurableSpace P] {φ : P→ι→ℝ}
    (hφ : Measurable φ) (hc : ∀ p v,|φ p v|≤1) (β : ℝ) (e : Bond n) :
    Tame (projectedBond β φ e) := by
  refine ⟨?_,|β/Real.sqrt (2*n)| * (Fintype.card ι:ℝ),?_⟩
  · unfold projectedBond
    apply Measurable.const_mul
    apply Finset.measurable_fun_sum
    intro v _
    exact (((measurable_pi_apply v).comp hφ).comp (measurable_pi_apply e.1)).mul
      (((measurable_pi_apply v).comp hφ).comp (measurable_pi_apply e.2))
  · intro x
    rw [projectedBond,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (g:=fun _=>1) (fun v _=>?_)).trans_eq ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hc _ v)).trans (hc _ v)
    · simp

/-- Conditional second-copy bound for the projected original n²
Wick covariance. The conditional first-copy Gram cap is D; d
bounds the true independent one-site law's linear MGF. -/
theorem projected_original_conditional [MeasurableSpace P]
    (ν : Measure P) [IsProbabilityMeasure ν] (hn : 0<n) (β : ℝ)
    (φ : P→ι→ℝ) (hφ : Measurable φ) (hc : ∀ p v,|φ p v|≤1)
    (x : Fin n→P) {d D : ℝ} (hd : 0≤d) (hθ : β^2*d*D<1)
    (hs : ∀ w : ι→ℝ,(∫ y,Real.exp (∑ v,w v*φ y v) ∂ν)≤Real.exp (d/2*(∑ v,(w v)^2)))
    (hx : ∀ w : ι→ℝ,(∑ i,(∑ u,φ (x i) u*w u)^2)≤(n:ℝ)*D*(∑ u,(w u)^2)) :
    (∫ y,Real.exp (rowDot (projectedBond β φ) x y) ∂iidPaths ν n)≤
      ∫ g : (ι×ι)→ℝ,Real.exp ((β^2*d*D)/2*(∑ j,(g j)^2)) ∂white (ι×ι) := by
  let κ := β/Real.sqrt (n:ℝ)
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hκ : κ^2=β^2/n := by unfold κ; rw [div_pow,Real.sq_sqrt hn'.le]
  have hEq : κ^2*d*(n:ℝ)*D=β^2*d*D := by rw [hκ]; field_simp
  have hS : κ^2/2=β^2/(2*n) := by rw [hκ]; ring
  simp_rw [projected_bond_covariance hn β φ x,← hS,← hEq]
  exact finite_projected_conditional ν φ hφ hc (fun i=>φ (x i)) hd hs hx (hEq ▸ hθ)

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.projected_bond_covariance
#print axioms SK.ProjectedOverlap.projected_original_conditional

