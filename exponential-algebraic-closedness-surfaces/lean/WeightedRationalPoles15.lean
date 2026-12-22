module
public import WeightedPhysicalPoles15
public import Mathlib.RingTheory.Localization.Integer
@[expose] public section
noncomputable section
open Set Module Matrix HahnSeries
namespace EAC.ResultI.Weighted15
variable {n:ℕ} {K:Type} [Field K] [CharZero K]

theorem clear_row_denominators (a:Fin n→ℚ) :
    ∃ (m:ℤ) (_:m≠0) (v:Row n), ∀i,(v i:ℚ)=(m:ℚ)*a i := by
  obtain ⟨m,all⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) a
  choose v eq using all
  exact ⟨m.val,nonZeroDivisors.coe_ne_zero m,v,fun i=>by simpa [zsmul_eq_mul] using eq i⟩

def rationalSeries (z:Fin n→Series K) (a:Fin n→ℚ) : Series K := ∑ i,(a i:K) • z i

theorem scalar_order (x:Series K) {c:K} (hc:c≠0) : (c • x).orderTop=x.orderTop := by
  apply le_antisymm _ (orderTop_le_orderTop_smul c x)
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using orderTop_le_orderTop_smul c⁻¹ (c • x)

theorem rational_to_integer (z:Fin n→Series K) (v:Row n) (a:Fin n→ℚ) (m:ℤ) (hm:m≠0)
    (eq:∀ i,(v i:ℚ)=(m:ℚ)*a i) : (rowSeries z v).orderTop=(rationalSeries z a).orderTop := by
  have h : rowSeries z v = (m:K) • rationalSeries z a := by
    rw [rowSeries_apply,rationalSeries,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _=>by
      rw [smul_smul,←show (v i:K)=(m:K)*(a i:K) by exact_mod_cast eq i]
      ext t
      simp [HahnSeries.coeff_smul,zsmul_eq_mul]
  rw [h]
  exact scalar_order (rationalSeries z a) (c:=(m:K)) (by exact_mod_cast hm)

/-- The integer adapted coordinates control every *rational* physical row,
not just the integer generators: clear its own common denominator only after
choosing the basis. The integer pole comes from the unchanged branch. -/
theorem rational_fast_orders {z:Fin n→Series K} {k l:ℕ}
    {U:Rows n n} {slow:Set (Fin n)}
    (fast : ∀v s:Row n,(∃j∉slow,v j≠0) → (∀j∉slow,s j=0) →
        ∃m:ℕ,k<m ∧ m≤l ∧ (rowSeries z (v ᵥ* U)).orderTop = -(m:WithTop ℤ) ∧
        (rowSeries z ((v+s) ᵥ* U)).orderTop = -(m:WithTop ℤ)) :
    ∀ (a:Fin n→ℚ), (∃j∉slow,a j≠0) →
      ∃m:ℕ,k<m ∧ m≤l ∧ (rationalSeries z (a ᵥ* U.map (Int.cast : ℤ→ℚ))).orderTop= -(m:WithTop ℤ) := by
  intro a ah
  obtain ⟨j,hj,ne⟩ := ah
  obtain ⟨b,bn,v,eq⟩ := clear_row_denominators a
  have has : v j≠0 := by
    intro zero
    have cp := eq j
    rw [zero,Int.cast_zero] at cp
    exact (mul_ne_zero (by exact_mod_cast bn) ne) cp.symm
  obtain ⟨m,mgt,mle,me,_⟩ := fast v 0 ⟨j,hj,has⟩ (by simp)
  refine ⟨m,mgt,mle,?_⟩
  rw [←me]
  symm
  apply rational_to_integer z _ _ b bn
  intro i
  simp only [Matrix.vecMul,dotProduct,Int.cast_sum,Int.cast_mul,Matrix.map_apply,eq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _=>mul_assoc .. 

end EAC.ResultI.Weighted15
end
