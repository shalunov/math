module
public import SKParameterCost

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {x y d : ℝ}

theorem cost_slice (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ≤ 1/2) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (X : Kern) (k : ℕ)
    (p : 0 < d) (q : d ≤ 1/2)
    (b : 2 + 2*(β^2+5)*Real.sqrt n ≤ powerScale n k γ ^ 2 * d^2)
    (i : Integrable (fun x => scoreCost n k Γ β γ X d (Function.update a k x)) boxSide) :
    (∫ x, scoreCost n k Γ β γ X d (Function.update a k x) ∂boxSide) ≤ 20*d := by
  let C := fun x => scoreCost n k Γ β γ X d (Function.update a k x)
  let S := Set.Ioc (1+d) (2-d)
  have ms : MeasurableSet S := measurableSet_Ioc
  have st : S ⊆ Set.Icc (1:ℝ) 2 := Set.Ioc_subset_Icc_self.trans
    (Set.Icc_subset_Icc (by linarith) (by linarith))
  have l : 1+d ≤ 2-d := by linarith
  have w : boxSide.real Sᶜ = 2*d := by
    rw [probReal_compl_eq_one_sub ms,boxSide,measureReal_restrict_apply ms,
      Set.inter_eq_self_of_subset_left st,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr l)]
    ring
  have s : (∫ x in Sᶜ, C x ∂boxSide) ≤ 2*d := by
    refine (setIntegral_mono_on i.integrableOn (integrable_const (1:ℝ)).integrableOn ms.compl ?_).trans ?_
    · intro x _
      unfold scoreCost
      split
      · exact min_le_left ..
      exact le_rfl
    rw [setIntegral_const,smul_eq_mul,mul_one,w]
  have m := mean_bill_area hg hb hn h ha X k p q
  have u := m.2
  rw [intervalIntegral.integral_of_le l] at u
  have e : boxSide.restrict S = volume.restrict S := Measure.restrict_restrict_of_subset st
  have r : IntegrableOn C S volume := by
    unfold IntegrableOn
    rw [← e]
    exact i.integrableOn
  have y : 0 < powerScale n k γ := by unfold powerScale;positivity
  change (∫ x, C x ∂boxSide) ≤ _
  rw [← integral_add_compl ms i]
  refine le_trans (add_le_add ?_ s) (show 18*d + 2*d ≤ 20*d by linarith)
  rw [e]
  refine (setIntegral_mono_on r ((m.1.1.const_mul 2).div_const (d * powerScale n k γ ^ 2)) ms ?_).trans ?_
  · intro x hx
    have v := hx.1
    have j := hx.2
    have z := varied_convex_mid (d:=d) (x:=x) hg hb hn h ha X k (by constructor <;> linarith)
      (by constructor <;> linarith) (by constructor <;> linarith)
    have g : 0 ≤ meanBill n Γ β γ X a k d x := by
      unfold meanBill bendGap
      exact add_nonneg (add_nonneg z (by norm_num)) (by positivity)
    have t : x ∈ Set.Icc (1+d) (2-d) := ⟨v.le,j⟩
    simp only [C,scoreCost,Function.update_self,if_pos t]
    apply (min_le_right ..).trans
    simp only [meanBill,bendGap,variedMean,variedLog,Function.update_idem]
    exact le_of_eq (abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) g) (by positivity)))
  rw [integral_div,integral_const_mul,div_le_iff₀ (by positivity)]
  linarith

-- REPORTS
end SK
end
end
#check SK.cost_slice
#print axioms SK.cost_slice
