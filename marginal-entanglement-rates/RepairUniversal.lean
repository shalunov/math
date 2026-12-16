module

public import RepairSchedule
public import RepairLottery

@[expose] public section


/-! A universal nonadaptive multiscale repair plan and its price. -/
open Matrix Finset Filter
open scoped MatrixOrder ComplexOrder Topology
noncomputable section
namespace Marginal
open Program
variable {A H : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H] [Zero H]

lemma common_schedule (H : Type) [Fintype H] [DecidableEq H] [Zero H]
    (N k : ℕ) (hN : Fintype.card A ≤ 4 * 4^(k+N)) :
    ∃ n, ∃ P : Program (A → H), Plan n P ∧
      n*2^k ≤ 24*(k+2)*Fintype.card A ∧
      ∀ ρ : Block A H, ρ.PosSemidef → Fintype.card A * bad (P.run ρ) ≤ price k ρ := by
  induction N generalizing k with
  | zero =>
    exact ⟨0,Program.idle _,.fixed .idle,by simp,
      fun ρ h => by rw [idle_run];exact terminal k hN h⟩
  | succ N ih =>
    by_cases ht : Fintype.card A ≤ 4 * 4^k
    · exact ⟨0,Program.idle _,.fixed .idle,by simp,
        fun ρ h => by rw [idle_run];exact terminal k ht h⟩
    have hk : 4^k ≤ Fintype.card A := by omega
    obtain ⟨a,P,hP,ha,hstep⟩ := lottery_round H k hk
    rw [show k+N.succ=k+1+N by omega] at hN
    obtain ⟨b,Q,hQ,hb,hfin⟩ := ih (k+1) hN
    refine ⟨a+b,P.thenDo Q,.seq hP hQ,schedule_step ha hb,?_⟩
    intro ρ h
    rw [run_then]
    exact (hfin _ (P.run_positive h)).trans (hstep ρ h)

/-- A single program is chosen for each size and tolerance, before the
input density matrix is supplied. -/
theorem universal_repair (A H : Type) [Fintype A] [DecidableEq A]
    [Fintype H] [DecidableEq H] [Zero H] (k : ℕ) :
    ∃ n, ∃ P : Program (A → H), Plan n P ∧
      n*2^k ≤ 24*(k+2)*Fintype.card A ∧
      ∀ ρ : Block A H, ρ.PosSemidef → Matrix.trace ρ = 1 →
      Fintype.card A * (1 - ((P.run ρ) 0 0).re) ≤ 4*(4:ℝ)^k * totalLoss ρ := by
  have hs : Fintype.card A ≤ 4 * 4^(k+level (Fintype.card A)) := by
    calc
      _ ≤ 4 ^ level (Fintype.card A) := Nat.le_pow_clog (by decide) _
      _ ≤ 4 ^ (k+level (Fintype.card A)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by omega
  obtain ⟨n,P,hP,hc,hj⟩ := common_schedule H _ k hs
  refine ⟨n,P,hP,hc,?_⟩
  intro ρ h ht
  have hbad := hj ρ h
  rw [failure_identity ((P.run_trace ρ).trans ht)] at hbad
  exact hbad.trans (initial k h)

#print axioms universal_repair
end Marginal
end
