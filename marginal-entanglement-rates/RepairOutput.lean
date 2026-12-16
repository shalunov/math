module

public import RepairGates
public import RepairRisk

@[expose] public section


/-! Marginal probabilities are physical one-site projector probabilities.
The joint criterion is fidelity with the pure product target. -/
open Finset Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Physical
open Program
variable {A H : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
variable (W : A → Matrix H H ℂ)
def encode (ρ : Block A H) := (copies A W)ᴴ * ρ * copies A W
def decode (ρ : Block A H) := copies A W * ρ * (copies A W)ᴴ
def applyPlan (P : Program (A → H)) (ρ : Block A H) := decode W (P.run (encode W ρ))

variable {W}
lemma encoded_pos {ρ : Block A H} (hρ : ρ.PosSemidef) : (encode W ρ).PosSemidef :=
  hρ.conjTranspose_mul_mul_same _

lemma encoded_trace (hW : ∀ i, (W i)ᴴ * W i = 1) (ρ : Block A H) :
    Matrix.trace (encode W ρ) = Matrix.trace ρ := by
  rw [encode,Matrix.trace_mul_comm,← Matrix.mul_assoc,right_basis hW,one_mul]

lemma enc_dec (hW : ∀ i, (W i)ᴴ * W i = 1) (ρ : Block A H) : encode W (decode W ρ) = ρ := by
  rw [encode,decode,← Matrix.mul_assoc,← Matrix.mul_assoc,left_basis hW,one_mul,
    Matrix.mul_assoc,left_basis hW,mul_one]

lemma dec_enc (hW : ∀ i, (W i)ᴴ * W i = 1) (ρ : Block A H) : decode W (encode W ρ) = ρ := by
  rw [decode,encode,← Matrix.mul_assoc,← Matrix.mul_assoc,right_basis hW,one_mul,
    Matrix.mul_assoc,right_basis hW,mul_one]

lemma positive_plan (P : Program (A → H)) {ρ : Block A H} (hρ : ρ.PosSemidef) :
    (applyPlan W P ρ).PosSemidef :=
  (P.run_positive (encoded_pos hρ)).mul_mul_conjTranspose_same _

lemma trace_plan (hW : ∀ i, (W i)ᴴ * W i = 1) (P : Program (A → H)) (ρ : Block A H) :
    Matrix.trace (applyPlan W P ρ) = Matrix.trace ρ := by
  rw [applyPlan,← encoded_trace hW (decode _ _),enc_dec hW,run_trace,encoded_trace hW]

variable [Zero H]
/-- Sum of infidelities with the pure target at each site. -/
def marginalLoss (W : A → Matrix H H ℂ) (ρ : Block A H) : ℝ :=
  ∑ i : A, (1 - (Matrix.trace (ρ * gate i (resetGate (W i) 0))).re)

/-- Product target, with one column per site. -/
def productTarget (W : A → Matrix H H ℂ) (y : A → H) := ∏ i, W i (y i) 0

def joint (W : A → Matrix H H ℂ) (ρ : Block A H) : ℝ :=
  (∑ x, ∑ y, star (productTarget W x) * ρ x y * productTarget W y).re

lemma joint_formula (W : A → Matrix H H ℂ) (ρ : Block A H) :
    joint W ρ = ((encode W ρ) 0 0).re := by
  simp only [joint,productTarget,encode,Matrix.mul_apply,Matrix.conjTranspose_apply,
    copies,Matrix.of_apply,Pi.zero_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

lemma site_diagonal (hW : ∀ i, (W i)ᴴ * W i = 1) (ρ : Block A H) (i : A) (x : A → H) :
    ((copies A W)ᴴ * ρ * (gate i (resetGate (W i) 0) * copies A W)) x x =
      if x i=0 then encode W ρ x x else 0 := by
  rw [Matrix.mul_apply]
  by_cases hx : x i = 0
  · rw [if_pos hx,encode,Matrix.mul_apply]
    apply sum_congr rfl;intro y _
    rw [gate_mul,full_reset hW,if_pos hx.symm]
    rw [show Function.update x i 0 = x by simpa [hx] using Function.update_eq_self i x]
  · rw [if_neg hx]
    apply sum_eq_zero;intro y _
    rw [gate_mul,full_reset hW,if_neg (Ne.symm hx),mul_zero]

lemma single_loss (hW : ∀ i, (W i)ᴴ * W i = 1) (ρ : Block A H) (ht : Matrix.trace ρ = 1)
    (i : A) :
    readout (encode W ρ) (siteLoss i) =
      1 - (Matrix.trace (ρ * gate i (resetGate (W i) 0))).re := by
  have hc : Matrix.trace ((copies A W)ᴴ * ρ * (gate i (resetGate (W i) 0) * copies A W)) =
      Matrix.trace (ρ * gate i (resetGate (W i) 0)) := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,right_basis hW,one_mul]
  have he : (Matrix.trace (encode W ρ)).re = 1 := by rw [encoded_trace hW,ht];rfl
  rw [← hc,← he]
  simp only [readout,Matrix.trace,diag_apply,Complex.re_sum,site_diagonal hW,← sum_sub_distrib]
  apply sum_congr rfl;intro x _
  by_cases hx : x i=0 <;> simp [siteLoss,hx]

lemma total_loss_eq (hW : ∀ i, (W i)ᴴ * W i = 1) (ρ : Block A H) (ht : Matrix.trace ρ = 1) :
    totalLoss (encode W ρ) = marginalLoss W ρ := by
  unfold totalLoss marginalLoss
  exact sum_congr rfl fun i _ => single_loss hW ρ ht i

#print axioms trace_plan
#print axioms joint_formula
#print axioms total_loss_eq
end Marginal.Physical
end
