module
public import SKSlicePrice

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

theorem part_discrepancy (hn : 0 < n) (hg : γ ∈ Set.Icc (0:ℝ) (1/2))
    (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) (β : ℝ) (s : Finset ℕ) (p q : History (n+1)) :
    |(∑ j, sliceLoad (id : Fin (n+1) → _) β γ a s j p * sliceLoad id β γ a s j q) -
     (∑ j, sliceLoad (Fin.castAdd 1 : Fin n → _) β γ a s j p *
        sliceLoad (Fin.castAdd 1) β γ a s j q)| ≤ 16 * (n:ℝ)^(2*γ-1) := by
  have e : pickedR id β (p,q) = staticCoord β (p,q) := (static_formula β (p,q)).symm
  rw [slice_dot (Nat.succ_pos n),slice_dot hn,e,Nat.cast_succ,← sum_sub_distrib]
  have u : pickedR (Fin.castAdd 1 : Fin n → _) β (p,q) = retainedCoord β (p,q) := rfl
  simp_rw [u,← mul_sub]
  have t := base_price.mul_right (2*(n:ℝ)^(2*γ-1))
  refine (Finset.abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun k : ℕ =>
    (1/2:ℝ)^k*(k+3)*(2*(n:ℝ)^(2*γ-1))) (fun k _ => ?_)).trans ?_)
  · simpa only [Real.norm_eq_abs,changeTerm] using change_price hn hg ha β (p,q) k
  · exact (t.summable.sum_le_tsum s (fun _ _ => by positivity)).trans_eq (t.tsum_eq.trans (by ring))

theorem finite_powers (μ : Measure (History (n+1))) [IsProbabilityMeasure μ]
    (hn : 0 < n) (hg : γ ∈ Set.Icc (0:ℝ) (1/2)) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2)
    (β : ℝ) (s : Finset ℕ) :
    |(∫ h : PowerDraw n, Real.log (expoZ μ (pickedPart (Fin.castAdd 1) β γ a s h)) ∂powerLaw n) -
     (∫ h, Real.log (expoZ μ (pickedPart id β γ a s h)) ∂powerLaw (n+1))| ≤
      16 * (n:ℝ)^(2*γ-1) := by
  rw [part_value,part_value,abs_sub_comm]
  exact bare_compare (slice_tame_load _ _ _ _ _) (slice_tame_load _ _ _ _ _)
    (by positivity) (part_discrepancy hn hg ha β s)

-- REPORTS
end SK
end
end
#check SK.part_discrepancy
#print axioms SK.part_discrepancy
#check SK.finite_powers
#print axioms SK.finite_powers
