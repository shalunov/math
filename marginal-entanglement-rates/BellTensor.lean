module

public import BellOutcome
public import BellTwirl

@[expose] public section

/-! The tensor product of the independently twirled raw outputs is
exactly the product law of the joint pure Bell-word projectors. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Hash
open Marginal.Seed
variable {I : Type} [Fintype I] [DecidableEq I]

def unbit (b : B) : Bool := if b=0 then false else true
@[simp] lemma read_bit : ∀ b, bit (unbit b) = b := by decide
@[simp] lemma write_bit : ∀ b, unbit (bit b) = b := by decide

def gather (a : Pair I) (i : I) : Two := (unbit (a.1 i),unbit (a.2 i))

def positions (I : Type) : Pair I ≃ (I → Two) where
  toFun := gather
  invFun := fun b => (fun i => bit (b i).1,fun i => bit (b i).2)
  left_inv a := by simp [gather]
  right_inv b := by funext i; simp [gather]

lemma sign_sum (f : I → B) : (∏ i, sign (f i)) = sign (∑ i, f i) := by
  let S : Finset I := univ
  change (∏ i ∈ S, sign (f i)) = sign (∑ i ∈ S, f i)
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T h ih => rw [prod_insert h,sum_insert h,sign_add,ih]

lemma vector_product (l : I → Label) (a : Pair I) :
    (∏ i, vec (l i) (gather a i)) = ket (Prod.fst ∘ l) (Prod.snd ∘ l) a.1 a.2 := by
  simp only [vec,parity,gather,read_bit,Fintype.prod_ite_zero,ket_z,sign_sum]
  congr 1
  · simp [funext_iff]

lemma ket_star (x y a b : Word I) : star (ket x y a b) = ket x y a b := by
  unfold ket; split <;> simp

lemma tensor_phi (l : I → Label) (a b : Pair I) :
    (∏ i, phi (l i) (gather a i) (gather b i)) =
      projector (Prod.fst ∘ l) (Prod.snd ∘ l) a b := by
  simp only [phi_apply,Finset.prod_div_distrib,Finset.prod_mul_distrib,vector_product,
    prod_const,card_univ,projector,outer,ket_star]
  simp [Word,B,Fintype.card_fun,ZMod.card]

def rawInput (ρ : Op Two) (a b : Pair I) := ∏ i, twirl ρ (gather a i) (gather b i)

lemma raw_decomposition {ρ : Op Two} (hs : State ρ) (a b : Pair I) :
    rawInput ρ a b = ∑ l : I → Label,
      (weight (law ρ) l : ℂ) * projector (Prod.fst ∘ l) (Prod.snd ∘ l) a b := by
  unfold rawInput
  simp_rw [twirl_decomposition hs]
  rw [Fintype.prod_sum]
  apply sum_congr rfl; intro l _
  rw [Finset.prod_mul_distrib,tensor_phi,weight,Complex.ofReal_prod]

#print axioms raw_decomposition
end Marginal.Hash
end
