module
public import StrictComplexPlaces14
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {ι σ : Type}

def plugBase (b : ι→ℂ) : MvPolynomial (ι⊕σ) ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval (Sum.elim (fun i=>C (b i)) X)

theorem plug_eval (P : MvPolynomial (ι⊕σ) ℂ) (b : ι→ℂ) (x : σ→ℂ) :
    eval x (plugBase b P)=eval (Sum.elim b x) P := by
  change (aeval x : MvPolynomial σ ℂ→ₐ[ℂ]ℂ) (aeval _ P)=aeval (Sum.elim b x) P
  rw [comp_aeval_apply]
  congr 1
  ext i
  rcases i with i|i <;> simp [plugBase]

theorem plug_uniform (P : MvPolynomial (ι⊕σ) ℂ) : ∃D,∀b : ι→ℂ,(plugBase b P).totalDegree≤D := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun b=>by simp [plugBase]⟩
  | add P Q p q =>
    obtain ⟨a,ha⟩:=p
    obtain ⟨b,hb⟩:=q
    exact ⟨max a b,fun t=>by rw [map_add]; exact (totalDegree_add _ _).trans (max_le_max (ha t) (hb t))⟩
  | mul_X P i p =>
    obtain ⟨a,ha⟩:=p
    refine ⟨a+1,fun t=>?_⟩
    rw [map_mul]
    apply (totalDegree_mul _ _).trans (Nat.add_le_add (ha t) _)
    rcases i with i|i <;> simp [plugBase]

end EAC.ResultI.Return14
end
