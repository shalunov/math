module

public import RepairRounds

@[expose] public section

/-! Risk bounds for arbitrary positive semidefinite inputs, including coherent
correlations among sites. No random model for the input is used. -/
open Finset Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal
open Program
variable {A H : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H] [Zero H]

abbrev Block (A H : Type) := Matrix (A → H) (A → H) ℂ
def penalty (k : ℕ) (x : A → H) : ℝ := risk (4^k) (defects x)
def price (k : ℕ) (ρ : Block A H) : ℝ := readout ρ (penalty k)
def miss (x : A → H) : ℝ := if x = 0 then 0 else 1
def siteLoss (i : A) (x : A → H) : ℝ := if x i = 0 then 0 else 1
def totalLoss (ρ : Block A H) : ℝ := ∑ i : A, readout ρ (siteLoss i)
def bad (ρ : Block A H) : ℝ := readout ρ miss

lemma diag_pos {ρ : Block A H} (h : ρ.PosSemidef) (x : A → H) :
    0 ≤ (ρ x x).re :=
  (Complex.nonneg_iff.mp (h.diag_nonneg (i:=x))).1

lemma readout_mono {ρ : Block A H} (h : ρ.PosSemidef)
    {L M : (A → H) → ℝ} (hh : ∀ x, L x ≤ M x) :
    readout ρ L ≤ readout ρ M :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hh x) (diag_pos h x)

lemma choose_for_state (k : ℕ) {ρ : Block A H} (h : ρ.PosSemidef) :
    ∃ f : A → Fin (width (Fintype.card A) k),
      readout ρ (fun x => (risk (4^(k+1)) (crowded f (defects x)):ℝ)) ≤ price k ρ := by
  let B := Fin (width (Fintype.card A) k)
  haveI : NeZero (width (Fintype.card A) k) := ⟨(width_pos _ _).ne'⟩
  let p : Finset A → ℝ := fun S => ∑ x : A → H, (if defects x = S then (ρ x x).re else 0)
  have hp : ∀ S, 0 ≤ p S := fun S => sum_nonneg fun x _ =>
    ite_nonneg (diag_pos h x) le_rfl
  have hw : Fintype.card A ≤ 4^k * Fintype.card B := by
    rw [show Fintype.card B = width (Fintype.card A) k by exact Fintype.card_fin _]
    apply width_ge
  obtain ⟨f,hf⟩ := choose_placement (B:=B) (4^k) (by positivity) hw p hp
  have law : ∀ L : Finset A → ℝ, (∑ S, p S * L S) = readout ρ (fun x => L (defects x)) := by
    intro L
    simp only [p,Finset.sum_mul]
    rw [sum_comm]
    simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    rfl
  rw [law,law] at hf
  refine ⟨f,?_⟩
  rw [pow_succ']
  exact hf

lemma one_round (k : ℕ) (hk : 4^k ≤ Fintype.card A)
    {ρ : Block A H} (h : ρ.PosSemidef) :
    ∃ n, ∃ P : Program (A → H), Builds n P ∧ n * 2^k ≤ 12 * (k+1) * Fintype.card A ∧
      price (k+1) (P.run ρ) ≤ price k ρ := by
  obtain ⟨f,hf⟩ := choose_for_state k h
  obtain ⟨P,hP,hS⟩ := round_program H f
  refine ⟨_,P,hP,round_bound k hk f,?_⟩
  unfold price
  rw [readout_run]
  refine le_trans (readout_mono h ?_) hf
  intro x
  refine P.pull_le fun b hb => ?_
  unfold penalty
  exact_mod_cast (risk_subset (4^(k+1)) (hS x b hb))

lemma terminal (k : ℕ) (hk : Fintype.card A ≤ 4 * 4^k)
    {ρ : Block A H} (h : ρ.PosSemidef) :
    Fintype.card A * bad ρ ≤ price k ρ := by
  rw [bad,price,readout,mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (diag_pos h x)
  by_cases hx : x=0
  · simp [miss,hx,penalty]
  have hx' : ∃ i, x i ≠ 0 := by
    by_contra! hh
    exact hx (funext hh)
  obtain ⟨i,hi⟩ := hx'
  have hc : 1 ≤ (defects x).card := card_pos.mpr ⟨i,mem_defects.mpr hi⟩
  rw [miss,if_neg hx,mul_one,penalty,risk]
  have ht := hk.trans (Nat.le_mul_of_pos_right (4*4^k) hc)
  rw [min_eq_left ht]

lemma sum_loss (ρ : Block A H) : totalLoss ρ = readout ρ (fun x => (defects x).card) := by
  simp only [totalLoss,readout]
  rw [sum_comm]
  apply sum_congr rfl;intro x _
  rw [← mul_sum]
  simp [siteLoss,defects,card_filter]

lemma initial (k : ℕ) {ρ : Block A H} (h : ρ.PosSemidef) :
    price k ρ ≤ 4 * (4:ℝ)^k * totalLoss ρ := by
  rw [sum_loss,price,readout,readout,mul_sum]
  apply sum_le_sum;intro x _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (diag_pos h x)
  rw [penalty,risk]
  exact_mod_cast min_le_right (Fintype.card A) (4 * 4^k * (defects x).card)

#print axioms one_round
#print axioms terminal
#print axioms initial
end Marginal
end
