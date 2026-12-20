module
public import SKColdCurrentBondDeletion
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped BigOperators Classical
namespace SKCold.Current

variable {E V : Type} [Fintype E] [Fintype V]

def bondAction (src dst : E → V) (J : E → ℝ) (σ : V → Parity) : ℝ :=
  ∑ e, J e * spinChar (σ (src e)+σ (dst e))

def taylorFactor (x : ℝ) (M : ℕ) : ℝ :=
  ∑ k : Fin M, x^(k:ℕ)/(Nat.factorial k : ℝ)

def truncatedPartition (src dst : E → V) (J : E → ℝ) (A : V → Parity) (M : ℕ) : ℝ :=
  ∑ σ : V → Parity, spinChar (spinDot σ A) *
    ∏ e, taylorFactor (J e * spinChar (σ (src e)+σ (dst e))) M

def currentW (J : E → ℝ) (m : E → ℕ) : ℝ :=
  ∏ e, J e ^ m e / (Nat.factorial (m e) : ℝ)

def currentCapSum (src dst : E → V) (J : E → ℝ) (A : V → Parity) (M : ℕ) : ℝ :=
  ∑ m : E → Fin M, if parity src dst (fun e => (m e : ℕ))=A then
    currentW J (fun e => m e) else 0

/-- Exact finite Taylor expansion of the original spin partition function into
the current sources. No abstract infinite rearrangement is invoked. -/
theorem partition_current_cap (src dst : E → V) (J : E → ℝ) (A : V → Parity) (M : ℕ) :
    truncatedPartition src dst J A M =
      (Fintype.card (V → Parity) : ℝ)*currentCapSum src dst J A M := by
  simp only [truncatedPartition,taylorFactor,Fintype.prod_sum,Finset.mul_sum,currentCapSum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  have weights (σ : V → Parity) :
      spinChar (spinDot σ A) *
        ∏ e, (J e * spinChar (σ (src e)+σ (dst e)))^(m e:ℕ)/(Nat.factorial (m e) : ℝ) =
      currentW J (fun e => m e) *
        (spinChar (spinDot σ A) * ∏ e, spinChar (σ (src e)+σ (dst e))^(m e:ℕ)) := by
    have he (e : E) :
        (J e * spinChar (σ (src e)+σ (dst e)))^(m e:ℕ)/(Nat.factorial (m e) : ℝ) =
          (J e^(m e:ℕ)/(Nat.factorial (m e) : ℝ)) *
          spinChar (σ (src e)+σ (dst e))^(m e:ℕ) := by rw [mul_pow];ring
    simp only [he, Finset.prod_mul_distrib, currentW]
    ring
  simp_rw [weights]
  rw [←Finset.mul_sum,spin_current_coefficient]
  split <;> simp [*,mul_comm]

theorem taylorFactor_limit (x : ℝ) :
    Tendsto (taylorFactor x) atTop (𝓝 (Real.exp x)) := by
  rw [Real.exp_eq_exp_ℝ]
  convert (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat using 1
  funext M
  exact Fin.sum_univ_eq_sum_range (fun n : ℕ => x^n / (Nat.factorial n : ℝ)) M

/-- Taking the cap to infinity gives the genuine original finite-volume spin
partition. The finite state/label products introduce no unproved interchange. -/
theorem truncatedPartition_limit (src dst : E → V) (J : E → ℝ) (A : V → Parity) :
    Tendsto (truncatedPartition src dst J A) atTop
      (𝓝 (spinPartition (bondAction src dst J) A)) := by
  unfold truncatedPartition spinPartition bondAction
  refine tendsto_finsetSum _ fun σ _ => ?_
  rw [Real.exp_sum]
  have h := tendsto_finsetProd (Finset.univ : Finset E)
    (fun e _ => taylorFactor_limit (J e * spinChar (σ (src e)+σ (dst e))))
  simpa only [mul_comm] using h.const_mul (spinChar (spinDot σ A))

theorem physicalCurrentCap_limit (src dst : E → V) (J : E → ℝ) (A : V → Parity) :
    Tendsto (fun M => (Fintype.card (V → Parity) : ℝ)*currentCapSum src dst J A M)
      atTop (𝓝 (spinPartition (bondAction src dst J) A)) :=
  (truncatedPartition_limit src dst J A).congr
    (fun M => partition_current_cap src dst J A M)

end SKCold.Current
end

#print axioms SKCold.Current.partition_current_cap
#print axioms SKCold.Current.physicalCurrentCap_limit
