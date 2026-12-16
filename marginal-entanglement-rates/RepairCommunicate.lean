module

public import RepairCompiler

@[expose] public section

/-! Sparse repair with no dependence of the protocol on the input state.
m-dimensional site index, L finite parties, at most d qubits per party
per site, and different target vectors allowed from site to site.
The zero-th column of each W i is its target. -/
open Matrix Finset Filter
open scoped MatrixOrder ComplexOrder Topology
noncomputable section
namespace Marginal.Physical
open Program Routing
variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
  {D : L → Type} [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)] [∀ p, Zero (D p)]

abbrev Lab (D : L → Type) := ∀ p, D p
abbrev Ensemble (A : Type) (D : L → Type) := Block A (Lab D)
def fees (l d : ℕ) := 4*l*(d+1)

structure Protocol {A : Type} [Fintype A] [DecidableEq A] (D : L → Type)
    [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)] [∀ p, Zero (D p)]
    (W : A → Matrix (Lab D) (Lab D) ℂ) (d : ℕ) where
  capacity : ∀ p, Fintype.card (D p) ≤ 2^d
  bits : ℕ
  channel : Ensemble A D → Ensemble A D
  executable : Circuit W (Fintype.card L) d bits channel
  positive : ∀ ρ, ρ.PosSemidef → (channel ρ).PosSemidef
  preserving : ∀ ρ, Matrix.trace (channel ρ) = Matrix.trace ρ

theorem spatial_repair (d : ℕ) (hd : ∀ p, Fintype.card (D p) ≤ 2^d)
    {W : A → Matrix (Lab D) (Lab D) ℂ} (hW : ∀ i, (W i)ᴴ * W i = 1) (k : ℕ) :
    ∃ P : Protocol D W d,
      P.bits * 2^k ≤ fees (Fintype.card L) d * (24*(k+2)*Fintype.card A) ∧
      ∀ ρ : Ensemble A D, ρ.PosSemidef → Matrix.trace ρ = 1 →
      Fintype.card A * (1 - joint W (P.channel ρ)) ≤ 4*(4:ℝ)^k * marginalLoss W ρ := by
  obtain ⟨n,P,hP,hc,hf⟩ := universal_repair A (Lab D) k
  refine ⟨⟨hd,_,applyPlan W P,compile_plan hW d (Fintype.card L) hP,
    fun _ => positive_plan P,trace_plan hW P⟩,?_,?_⟩
  · change fees (Fintype.card L) d*n*2^k ≤ _
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ hc
  · intro ρ h ht
    change Fintype.card A * (1 - joint W (applyPlan W P ρ)) ≤ _
    rw [joint_formula,applyPlan,enc_dec hW,← total_loss_eq hW ρ ht]
    exact hf _ (encoded_pos h) ((encoded_trace hW ρ).trans ht)

theorem universal_cost (l d : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ k : ℕ, (fees l d:ℝ) * (24*((k:ℝ)+2)/2^k) < δ := by
  have h := (relative_cost_zero.const_mul (fees l d:ℝ))
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds hδ)).exists

theorem sparse_repair (d : ℕ) (hd : ∀ p, Fintype.card (D p) ≤ 2^d)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (W : A → Matrix (Lab D) (Lab D) ℂ), (∀ i, (W i)ᴴ * W i = 1) →
    ∃ P : Protocol D W d, (P.bits:ℝ) ≤ δ * Fintype.card A ∧
      ∀ ρ : Ensemble A D, ρ.PosSemidef → Matrix.trace ρ = 1 →
      marginalLoss W ρ ≤ ε * Fintype.card A → 1 - joint W (P.channel ρ) ≤ δ := by
  obtain ⟨k,hk⟩ := universal_cost (Fintype.card L) d δ hδ
  refine ⟨δ / (4*4^k),by positivity,?_⟩
  intro A _ _ _ W hW
  obtain ⟨P,hc,hf⟩ := spatial_repair d hd hW k
  have hm : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  have hv : 0 < (2:ℝ)^k := by positivity
  refine ⟨P,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hv
    rw [← mul_div_assoc] at hk
    calc
      _ ≤ (fees (Fintype.card L) d:ℝ)*(24*((k:ℝ)+2)*Fintype.card A) := by exact_mod_cast hc
      _ = (fees (Fintype.card L) d:ℝ)*(24*((k:ℝ)+2))*Fintype.card A := by ring
      _ ≤ (δ*2^k)*Fintype.card A := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hv).mp hk).le hm.le
      _ = _ := by ring
  · intro ρ h ht he
    apply le_of_mul_le_mul_left _ hm
    refine (hf ρ h ht).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity),mul_comm]

#print axioms spatial_repair
#print axioms sparse_repair
end Marginal.Physical
end
