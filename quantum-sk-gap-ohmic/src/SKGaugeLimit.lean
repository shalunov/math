module
public import SKSpinGauge

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

open Matrix NormedSpace
theorem twisted_cycle (v : Cube n) (h : ℝ) (A B : SpinMat n) :
    realTr (twist v h A * twist v (-h) B) =
      realTr (A * gauge v (-(2*h)) * B * gauge v (2*h)) := by
  simp only [twist,neg_neg,realTr,Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc A,gauge_join,Matrix.mul_assoc _ (gauge v h),gauge_join,
    show -h + -h = -(2*h) by ring,show h+h=2*h by ring]

theorem real_partition (d : Cube n → ℝ) (Γ β : ℝ) :
    realTr (exp ((-β) • ham d Γ)) = partition (basis d Γ) β := by
  have h := propM_energy d Γ 0 β
  rw [propM,zero_sub,sub_zero] at h
  rw [realTr,h,Z_trace (basis d Γ),Complex.ofReal_re]

theorem gauge_limit (v : Cube n) (d : Cube n → ℝ) (Γ h : ℝ) (hb : 0 < β)
    {t : ℝ} (ht : t ∈ Set.Icc 0 β) :
    realTr (propM d Γ t β * gauge v (-(2*h)) * propM d Γ 0 t * gauge v (2*h)) ≤
      partition (basis d (Γ * Real.cosh (2*h))) β := by
  let X := twist v h (ham d Γ)
  let a := 2-2*t/β
  have ha : a ∈ Set.Icc 0 2 := by
    unfold a
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by linarith [ht.2])),
      sub_le_self _ (div_nonneg (by linarith [ht.1]) hb.le)⟩
  have r := trace_dyadic ((-β/2) • X) ha
  have s : star (ham d Γ) = ham d Γ := Micro.hermitian d Γ
  have z : a*(-β/2) = t-β := by unfold a;field_simp;ring
  have y : (2-a)*(-β/2) = 0-t := by unfold a;field_simp;ring
  unfold X at r
  rw [star_smul,star_trivial,twist_star,s,← smul_add,twist_symm,smul_smul,smul_smul,smul_smul,
    z,y,show (-β/2)*2 = -β by ring,twist_exp,twist_exp,twisted_cycle,real_partition] at r
  exact r

-- REPORTS
end SK
end
end
#check SK.twisted_cycle
#print axioms SK.twisted_cycle
#check SK.real_partition
#print axioms SK.real_partition
#check SK.gauge_limit
#print axioms SK.gauge_limit
