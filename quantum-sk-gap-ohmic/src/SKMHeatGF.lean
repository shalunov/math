module
public import SKMHeatLink

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {M B A : BTable} {c : Pattern m l}
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {F : ℝ → P → ℝ} {f : ℝ → ℝ}

theorem loss_lt (L : ℝ) : lossY L < 1 := sub_lt_self _ (Real.exp_pos _)

theorem mark_gf (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (k l : ℕ) (r : ℕ → ℝ)
    (μ : Measure P) [IsProbabilityMeasure μ] (h : boundedBranch L F) {z : ℝ}
    (w : HasSum (coefficientGF ρ k l r
        (fixedMom (logBranch μ (slabMass (overlapMarginal ρ) k l) F))) z) :
    HasSum (coefficientGF ρ k l r (lossMom μ F)) z := by
  have p : 0 ≤ slabMass (overlapMarginal ρ) k l := measureReal_nonneg
  have g := branch_bounds h p μ
  have b := loss_range (g 0)
  exact gf_replace hg hb s (loss_primitive h p μ) (loss_nice h μ).2
    (fixed_nice (branch_meas μ h.1 _) g).2 (pin_nice h p μ).2
    (b.1.trans b.2) (loss_lt _) r w

theorem fixed_gf (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (k l : ℕ) (r : ℕ → ℝ)
    (u : Measurable f) (b : ∀ y, -f y ∈ Set.Icc 0 L) :
    HasSum (coefficientGF ρ k l r (fixedMom f))
      (-heatTower (slabMass (overlapMarginal ρ) k) r l f 0) := by
  induction l generalizing f with
  | zero =>
    have h : |lossY (-f 0)| < 1 := by
      rw [abs_of_nonneg (loss_range (b 0)).1];exact loss_lt _
    have z := Real.hasSum_pow_div_log_of_abs_lt_one h
    rw [show 1-lossY (-f 0) = Real.exp (f 0) by simp [lossY],Real.log_exp] at z
    have a : coefficientGF ρ k 0 r (fixedMom f) = (fun n : ℕ => lossY (-f 0) ^ (n+1) / ((n:ℝ)+1)) := by
      funext n
      simp [coefficientGF,mixKeys,bundle_power,field]
    rw [a]
    exact z
  | succ l ih =>
    let μ := gaussianReal 0 1
    let d := slabMass (overlapMarginal ρ) k l
    let G := gaussianMark f (r l)
    have h : boundedBranch L G :=
      ⟨by unfold Function.uncurry G gaussianMark;fun_prop,fun _ _ => b _⟩
    have z := ih (branch_meas μ h.1 d) (branch_bounds h (show 0 ≤ d from measureReal_nonneg) μ)
    have v := mark_gf hg hb s k l r μ h z
    have w : coefficientGF ρ k (l+1) r (fixedMom f) = coefficientGF ρ k l r (lossMom μ G) := by
      funext n
      unfold coefficientGF mixKeys
      congr 1
      apply integral_congr_ae
      filter_upwards [Measure.support_mem_ae] with x hx
      exact gaussian_link hg hb s hx k l (n+1) r u b
    rw [w]
    unfold G μ at v
    rw [gaussian_branch u] at v
    exact v

theorem branch_gf (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (k l : ℕ) (r : ℕ → ℝ)
    (μ : Measure P) [IsProbabilityMeasure μ] (h : boundedBranch L F) :
    HasSum (coefficientGF ρ k l r (lossMom μ F))
      (-heatTower (slabMass (overlapMarginal ρ) k) r l
        (logBranch μ (slabMass (overlapMarginal ρ) k l) F) 0) :=
  mark_gf hg hb s k l r μ h (fixed_gf hg hb s k l r (branch_meas μ h.1 _)
    (branch_bounds h measureReal_nonneg μ))

-- REPORTS
end SK
end
end
#check SK.loss_lt
#print axioms SK.loss_lt
#check SK.mark_gf
#print axioms SK.mark_gf
#check SK.fixed_gf
#print axioms SK.fixed_gf
#check SK.branch_gf
#print axioms SK.branch_gf
