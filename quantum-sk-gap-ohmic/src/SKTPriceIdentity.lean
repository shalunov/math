module
public import SKTTrialLoads

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


theorem flat_log_pool [NeZero m] (f : Fin m → ℝ) :
    Real.log (∫ i, Real.exp (f i) ∂flat m) = logPool f - Real.log m := by
  have h := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [flat_integral, Real.log_div (pool_pos f).ne' (by positivity)]
  rfl

theorem trial_spin [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (k n : ℕ)
    (c : LeafCode m) :
    treeSpinPrice Γ β X n (flat m) 0 (trialLoad k c (fun j => β^2 * level k j)) =
    (∫ z, treeNum c (treeSite β k) (terminalLog Γ β X 1) 0 z
      ∂white (Fin n × Wind m (k+1))) - Real.log m := by
  have h := light_int (light_num c (treeSite β k) (terminal_controlled hg hb X)
    (0 : Fin n → ℝ) (k+1))
  have q := integral_sub h (integrable_const (Real.log m))
  rw [integral_const,probReal_univ,one_smul] at q
  rw [← q,treeSpinPrice]
  apply integral_congr_ae
  filter_upwards with z
  rw [flat_log_pool]
  simp only [treeNum,Pi.zero_apply,zero_add,site_trail hb]

theorem trial_cost [NeZero m] (β : ℝ) (k n : ℕ) (c : LeafCode m) :
    wickValue (flat m) 0 (trialLoad k c (fun j => n * (β^2/2) * level k j ^ 2)) =
    -((n:ℝ)*β^2/4) + costAvg (k+1) c (fun j => Real.sqrt n * treeSlope β k j) - Real.log m := by
  let r := fun j => Real.sqrt n * treeSlope β k j
  have j := light_int (light_cost c r (k+1))
  have h : Integrable (fun z => -((n:ℝ)*β^2/4) + treeCost c r z) (white (Wind m (k+1))) :=
    (integrable_const _).add j
  have q := integral_sub h (integrable_const (Real.log m))
  rw [integral_add (integrable_const _) j, integral_const,probReal_univ,one_smul,
    integral_const,probReal_univ,one_smul] at q
  unfold costAvg
  rw [← q,wickValue,gValue]
  apply integral_congr_ae
  filter_upwards with z
  change Real.log (∫ i, Real.exp (rowNoise (trialLoad k c
    (fun j => n * (β^2/2) * level k j ^ 2)) z i) ∂flat m) = _
  rw [flat_log_pool]
  rw [show rowNoise (trialLoad k c (fun j => n * (β^2/2) * level k j ^ 2)) z = _
    from funext (cost_trail β k n c z), pool_shift]
  rfl

theorem trial_identity [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (k n : ℕ)
    (c : LeafCode m) :
    trialPrice Γ β X k n c =
    (∫ z, treeNum c (treeSite β k) (terminalLog Γ β X 1) 0 z
      ∂white (Fin n × Wind m (k+1))) -
    costAvg (k+1) c (fun j => Real.sqrt n * treeSlope β k j) + (n:ℝ)*β^2/4 := by
  rw [trialPrice,trial_spin hg hb,trial_cost]
  ring

-- REPORTS
end SK
end
end
#check SK.flat_log_pool
#print axioms SK.flat_log_pool
#check SK.trial_spin
#print axioms SK.trial_spin
#check SK.trial_cost
#print axioms SK.trial_cost
#check SK.trial_identity
#print axioms SK.trial_identity
