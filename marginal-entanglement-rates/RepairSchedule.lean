module

public import RepairRisk

@[expose] public section


/-! A uniform finite-block theorem for correlated sparse errors. The initial
scale k can be fixed in terms of the tolerated communication fraction only.
No lower bound on the block length and no convergence-rate promise is used. -/
open Finset Matrix Filter
open scoped MatrixOrder ComplexOrder Topology
noncomputable section
namespace Marginal
open Program
variable {A H : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H] [Zero H]

lemma idle_run {X : Type} [Fintype X] [DecidableEq X] (ρ : Matrix X X ℂ) :
    (Program.idle X).run ρ = ρ := by
  change (∑ b : Unit, (Program.idle X).K b * ρ * ((Program.idle X).K b)ᴴ) = ρ
  simp [Program.K_idle]

lemma schedule (N k : ℕ) (hN : Fintype.card A ≤ 4 * 4^(k+N))
    {ρ : Block A H} (h : ρ.PosSemidef) :
    ∃ n, ∃ P : Program (A → H), Builds n P ∧
      n*2^k ≤ 24*(k+2)*Fintype.card A ∧
      Fintype.card A * bad (P.run ρ) ≤ price k ρ := by
  induction N generalizing k ρ with
  | zero =>
    exact ⟨0,Program.idle _,.idle,by simp, by rw [idle_run];exact terminal k hN h⟩
  | succ N ih =>
    by_cases ht : Fintype.card A ≤ 4 * 4^k
    · exact ⟨0,Program.idle _,.idle,by simp, by rw [idle_run];exact terminal k ht h⟩
    have hk : 4^k ≤ Fintype.card A := by omega
    obtain ⟨a,P,hP,ha,hstep⟩ := one_round k hk h
    rw [show k+N.succ=k+1+N by omega] at hN
    obtain ⟨b,Q,hQ,hb,hfin⟩ := ih (k+1) hN (P.run_positive h)
    refine ⟨a+b,P.thenDo Q,.seq hP hQ,schedule_step ha hb,?_⟩
    rw [run_then]
    exact hfin.trans hstep

lemma failure_identity {ρ : Block A H} (ht : Matrix.trace ρ = 1) :
    bad ρ = 1 - (ρ 0 0).re := by
  have h : ∑ x, (ρ x x).re = 1 := by
    rw [← Complex.re_sum]
    change (Matrix.trace ρ).re = 1
    simp [ht]
  rw [bad,readout]
  calc
    _ = ∑ x, ((ρ x x).re - if x = 0 then (ρ x x).re else 0) := by
      apply sum_congr rfl;intro x _
      by_cases hx : x=0 <;> simp [miss,hx]
    _ = _ := by rw [sum_sub_distrib,h];simp

/-- Universal discrete tradeoff, using the all-zero basis vector as the target product. -/
theorem repair (k : ℕ) (ρ : Block A H) (h : ρ.PosSemidef) (ht : Matrix.trace ρ = 1) :
    ∃ n, ∃ P : Program (A → H), Builds n P ∧
      n*2^k ≤ 24*(k+2)*Fintype.card A ∧
      Fintype.card A * (1 - ((P.run ρ) 0 0).re) ≤ 4*(4:ℝ)^k * totalLoss ρ := by
  have hs : Fintype.card A ≤ 4 * 4^(k+level (Fintype.card A)) := by
    calc
      _ ≤ 4 ^ level (Fintype.card A) := Nat.le_pow_clog (by decide) _
      _ ≤ 4 ^ (k+level (Fintype.card A)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by omega
  obtain ⟨n,P,hP,hc,hj⟩ := schedule _ k hs h
  rw [failure_identity ((P.run_trace ρ).trans ht)] at hj
  exact ⟨n,P,hP,hc,hj.trans (initial k h)⟩

/-- Uniformity over the number of sites, arbitrary correlations, and even
the single-site Hilbert-space dimension. Communication units here count the
dyadic search costs, so converting to qubits also depends on site dimension. -/
theorem uniform_repair (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (A H : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype H] [DecidableEq H] [Zero H] (ρ : Block A H),
    ρ.PosSemidef → Matrix.trace ρ = 1 → totalLoss ρ ≤ ε * Fintype.card A →
    ∃ n, ∃ P : Program (A → H), Builds n P ∧ (n:ℝ) ≤ δ * Fintype.card A ∧
      1 - ((P.run ρ) 0 0).re ≤ δ := by
  obtain ⟨k,hk⟩ := (relative_cost_zero.eventually (gt_mem_nhds hδ)).exists
  change 24*((k:ℝ)+2) / 2^k < δ at hk
  refine ⟨δ / (4*4^k), by positivity, ?_⟩
  intro A H _ _ _ _ _ _ ρ h ht he
  obtain ⟨n,P,hP,hc,hj⟩ := repair k ρ h ht
  have hu : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  have hv : 0 < (2:ℝ)^k := by positivity
  refine ⟨n,P,hP,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hv
    calc
      _ ≤ 24*((k:ℝ)+2)*Fintype.card A := by exact_mod_cast hc
      _ ≤ (δ * 2^k) * Fintype.card A :=
        mul_le_mul_of_nonneg_right ((div_lt_iff₀ hv).mp hk).le hu.le
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ hu
    refine hj.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
    have hv' : (4:ℝ) * 4^k ≠ 0 := by positivity
    rw [← mul_assoc,mul_div_cancel₀ _ hv',mul_comm]

#print axioms repair
#print axioms uniform_repair
end Marginal
end
