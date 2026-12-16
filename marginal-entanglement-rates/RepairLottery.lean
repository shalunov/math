module

public import RepairRisk
public import Mathlib.Data.Fintype.Sigma

@[expose] public section


/-! A single random-placement protocol works for every input. The
randomness can be public: no party needs to know the pattern distribution. -/
open Finset Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal
open Program
variable {A H I X : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
    [Zero H] [Fintype I] [Nonempty I]

def lottery (F : I → Program X) : Program X where
  Branch := Σ i, (F i).Branch
  move b x := (F b.1).move b.2 x
  amp b x := (F b.1).amp b.2 x / Real.sqrt (Fintype.card I)
  unit x := by
    have hi : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Fintype.sum_sigma]
    simp only [div_pow,Real.sq_sqrt hi.le,← sum_div,Program.unit,sum_const,card_univ,
      nsmul_eq_mul,mul_one,div_self hi.ne']
  inj b x y hx hy he := (F b.1).inj _ _ _ (fun e => hx (by rw [e,zero_div]))
    (fun e => hy (by rw [e,zero_div])) he

lemma lottery_pull [Fintype X] [DecidableEq X] (F : I → Program X) (L : X → ℝ) (x : X) :
    (lottery F).pull L x = (∑ i, (F i).pull L x) / (Fintype.card I:ℝ) := by
  have hi : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  change (∑ b : Σ i, (F i).Branch, ((F b.1).amp b.2 x / Real.sqrt (Fintype.card I))^2 *
    L ((F b.1).move b.2 x)) = _
  rw [Fintype.sum_sigma]
  simp only [pull,div_pow,Real.sq_sqrt hi.le,
    div_mul_eq_mul_div,← sum_div]

/-- Worst-case price, including every outcome of the public randomness. -/
inductive Plan : ℕ → Program (A → H) → Prop where
  | fixed {n} {P : Program (A → H)} : Builds n P → Plan n P
  | seq {n m} {P Q : Program (A → H)} : Plan n P → Plan m Q → Plan (n+m) (P.thenDo Q)
  | select {I : Type} [Fintype I] [Nonempty I] (F : I → Program (A → H))
      (n : I → ℕ) (c : ℕ) : (∀ i, Builds (n i) (F i)) → (∀ i, n i ≤ c) → Plan c (lottery F)

lemma lottery_round (H : Type) [Fintype H] [DecidableEq H] [Zero H]
    (k : ℕ) (hk : 4^k ≤ Fintype.card A) :
    ∃ n, ∃ P : Program (A → H), Plan n P ∧ n * 2^k ≤ 12 * (k+1) * Fintype.card A ∧
      ∀ ρ : Block A H, ρ.PosSemidef → price (k+1) (P.run ρ) ≤ price k ρ := by
  let B := Fin (width (Fintype.card A) k)
  haveI : NeZero (width (Fintype.card A) k) := ⟨(width_pos _ _).ne'⟩
  have hw : Fintype.card A ≤ 4^k * Fintype.card B := by
    rw [show Fintype.card B = width (Fintype.card A) k by exact Fintype.card_fin _]
    apply width_ge
  choose F hF hS using (fun f : A → B => round_program H f)
  let c := (12*(k+1)*Fintype.card A) / 2^k
  have hc (f : A → B) : roundCost f ≤ c :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 2^k)).mpr (round_bound k hk f)
  refine ⟨c,lottery F,.select F roundCost c hF hc,Nat.div_mul_le_self _ _,?_⟩
  intro ρ h
  unfold price
  rw [readout_run]
  apply readout_mono h
  intro x
  rw [lottery_pull]
  have hi : 0 < (Fintype.card (A → B):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hi,mul_comm]
  calc
    _ ≤ ∑ f : A → B, (risk (4*4^k) (crowded f (defects x)):ℝ) := by
      apply sum_le_sum;intro f _
      apply Program.pull_le;intro b hb
      rw [penalty,pow_succ']
      exact_mod_cast risk_subset (4*4^k) (hS f x b hb)
    _ ≤ _ := by
      unfold penalty
      exact_mod_cast total_risk (B:=B) (4^k) (by positivity) hw (defects x)

#print axioms lottery_round
end Marginal
end
