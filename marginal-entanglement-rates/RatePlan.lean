module

public import RateOps
public import RepairService

@[expose] public section


/-! Retain the Kraus representation when compiling the repair plan.
This allows exact tensoring on different connected components, without
assuming that components' input states are independent. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
open Program Physical
variable {H A : Type} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  {W : A → Op H}

def decodedK (W : A → Op H) (P : Program (A → H)) (b : P.Branch) :=
  copies A W * P.K b * (copies A W)ᴴ

def decodedOps (hW : ∀ i, (W i)ᴴ*W i=1) (P : Program (A → H)) : Ops (A → H) where
  Index := P.Branch
  K := decodedK W P
  full := by
    have e (b : P.Branch) : (decodedK W P b)ᴴ * decodedK W P b =
        copies A W * ((P.K b)ᴴ * P.K b) * (copies A W)ᴴ := by
      rw [decodedK,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (copies A W)ᴴ (copies A W),left_basis hW,one_mul]
    simp_rw [e]
    rw [← Matrix.sum_mul,← Matrix.mul_sum,P.complete,mul_one,right_basis hW]

lemma decoded_run (hW : ∀ i, (W i)ᴴ*W i=1) (P : Program (A → H)) :
    (decodedOps hW P).run = applyPlan W P := by
  funext ρ
  change (∑ b, substate (decodedK W P b) ρ) = _
  rw [applyPlan,decode,Program.run,Matrix.mul_sum,Matrix.sum_mul]
  apply sum_congr rfl;intro b _
  simp only [substate,decodedK,encode,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

#print axioms decoded_run
end Marginal.Seed
end
