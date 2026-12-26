import MBV.Prescribed
import MBV.FirstCut
import MBV.FuncCut

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {κ θ : Cardinal.{u}} {A : GroundScale κ θ}

/-- The bound on lists of functions used at the successor entries of
17.3.1. This concerns all Boolean functional matrices. -/
def TailFunctions (P : Type u) [Preorder P] : Prop :=
  ∀ ρ : Cardinal.{u}, ρ.IsSingular → ∀ e, ℵ₀ ≤ e → e < ρ →
    ∃ t < ρ, ∀ b, t ≤ b → succ b < ρ →
      FunctionBank P (DeltaCount.Stage e) (DeltaCount.Stage (succ b)) (succ b)

theorem tail_functions (hκ : κ.IsSingular) (d : ∀ i, Factor (A.ν i))
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a) :
    TailFunctions (ProductOrder d) := by
  intro ρ hr e he her
  refine ⟨succ (succ (succ e)),hr.isSuccLimit.succ_lt
    (hr.isSuccLimit.succ_lt (hr.isSuccLimit.succ_lt her)),?_⟩
  intro b hb _
  have h : e ≤ b := (((le_succ e).trans (le_succ _)).trans (le_succ _)).trans hb
  have hx : #(DeltaCount.Stage e) ≤ b := (mk_ord_toType _).trans_le h
  by_cases hef : e < κ
  · obtain ⟨i,hi,hi'⟩ := head_for_exponent d gch he hef
    exact function_cut hκ A d gch i ((mk_ord_toType e).trans_lt hi)
      (count_functions (he.trans h) gch hx (hi'.trans hb) (mk_ord_toType _))
  · have hp := (A.product_bounds hκ (fun j => (d j).carrier) (fun j => (d j).size) gch).2.2
    have hp' : #(ProductOrder d) ≤ b := hp.trans ((succ_le_succ (le_of_not_gt hef)).trans
      (((le_succ _).trans (le_succ _)).trans hb))
    exact function_all (count_functions (he.trans h) gch hx hp' (mk_ord_toType _))


#print axioms tail_functions
end MixedBV
end
