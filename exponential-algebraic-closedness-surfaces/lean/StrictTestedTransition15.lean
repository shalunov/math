module
public import StrictTransitionForms15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Matrix Module
open scoped ComplexConjugate
namespace EAC.ResultI.StrictCone
variable {d n r s : ℕ}

def amendedLinear (ψ : Vec d → ℂ) (P : Matrix (Fin r) (Fin n) ℂ) (g : Fin n → Vec d → ℂ)
    (x : Vec d) : Vec d →L[ℂ] Vec (r+1) :=
  ContinuousLinearMap.pi (Fin.cons (complexPart (fderiv ℝ ψ x)) (fun i =>
    ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin r => ℂ) i).comp P.mulVecLin.toContinuousLinearMap).comp
      (torusDifferential g x)))

def testLogForm (ψ : Vec d → ℂ) (P : Matrix (Fin r) (Fin n) ℂ) (g : Fin n → Vec d → ℂ)
    (x : Vec d) : (Vec d) [⋀^Fin (r+1)]→L[ℂ] ℂ :=
  (stdVolume (r+1)).compContinuousLinearMap (amendedLinear ψ P g x)

theorem amendedLinear_head (ψ : Vec d → ℂ) (P : Matrix (Fin r) (Fin n) ℂ)
    (g : Fin n → Vec d → ℂ) (x v : Vec d) : amendedLinear ψ P g x v 0 = dZ ψ x v := by
  rw [← show complexPart (fderiv ℝ ψ x) v = dZ ψ x v from complexPart_apply ..]
  simp [amendedLinear]

theorem amendedLinear_tail (ψ : Vec d → ℂ) (P : Matrix (Fin r) (Fin n) ℂ)
    (g : Fin n → Vec d → ℂ) (x v : Vec d) (b : Fin r) :
    amendedLinear ψ P g x v b.succ = ∑ i, P b i * (fderiv ℂ (g i) x v / g i x) := by
  simp [amendedLinear,torusDifferential,Matrix.mulVec,dotProduct,div_eq_inv_mul]

theorem testLogForm_expansion (ψ : Vec d → ℂ) (P : Matrix (Fin r) (Fin n) ℂ)
    (g : Fin n → Vec d → ℂ) (x : Vec d) (v : Fin (r+1) → Vec d) :
    testLogForm ψ P g x v = ∑ j, (-1 : ℂ)^j.val * dZ ψ x (v j) *
      invariantForm P g x (j.removeNth v) := by
  let A : Matrix (Fin (r+1)) (Fin (r+1)) ℂ := fun a b => amendedLinear ψ P g x (v a) b
  change A.det = _
  rw [Matrix.det_succ_column_zero A]
  apply Finset.sum_congr rfl; intro j _
  have q : A j 0 = dZ ψ x (v j) := amendedLinear_head .. 
  rw [q]
  apply congrArg (fun t => (-1 : ℂ)^j.val * dZ ψ x (v j) * t)
  rw [invariantForm_apply]
  apply congrArg Matrix.det; ext a b
  exact amendedLinear_tail ψ P g x (v (j.succAbove a)) b 

theorem testLogForm_pullback (ψ : Vec d → ℂ) (P : Matrix (Fin r) (Fin n) ℂ)
    (g : Fin n → Vec d → ℂ) (φ : Vec s → Vec d) (x : Vec s) (v : Fin (r+1) → Vec s)
    (hψ : DifferentiableAt ℝ ψ (φ x)) (hg : ∀ i, DifferentiableAt ℂ (g i) (φ x))
    (hφ : DifferentiableAt ℂ φ x) :
    testLogForm (ψ ∘ φ) P (fun i => g i ∘ φ) x v =
      testLogForm ψ P g (φ x) (fun i => fderiv ℂ φ x (v i)) := by
  rw [testLogForm_expansion,testLogForm_expansion]
  apply Finset.sum_congr rfl; intro j _
  rw [dZ_comp_chart ψ φ x _ hψ hφ,invariantForm_pullback]
  · rfl
  · exact hg
  · exact hφ

def testedFlux (ψ : Vec (d+1) → ℂ) (P : Matrix (Fin (d+1)) (Fin n) ℂ)
    (g : Fin n → Vec (d+1) → ℂ) (x : Vec (d+1)) : ℂ :=
  ∑ j, (-1 : ℂ)^j.val * dZ ψ x (axis j) * cofactorFlux P g axis j x

theorem testedFlux_eq (ψ : Vec (d+1) → ℂ) (P : Matrix (Fin (d+1)) (Fin n) ℂ)
    (g : Fin n → Vec (d+1) → ℂ) (x : Vec (d+1)) :
    testedFlux ψ P g x = logHeight (P 0) g x * testLogForm ψ (fun i => P i.succ) g x axis *
      conj (invariantForm P g x axis) := by
  rw [testLogForm_expansion ψ (fun i => P i.succ) g x axis,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  unfold cofactorFlux
  ring

/-- Exact overlap law for the entire tested flux (summing normal components
before changing complex coordinates). -/
theorem testedFlux_change (ψ : Vec (d+1) → ℂ) (P : Matrix (Fin (d+1)) (Fin n) ℂ)
    (g : Fin n → Vec (d+1) → ℂ) (φ : Vec (d+1) → Vec (d+1)) (x : Vec (d+1))
    (hψ : DifferentiableAt ℝ ψ (φ x)) (hg : ∀ i, DifferentiableAt ℂ (g i) (φ x))
    (hφ : DifferentiableAt ℂ φ x) :
    testedFlux (ψ ∘ φ) P (fun i => g i ∘ φ) x =
      (‖(fderiv ℂ φ x).det‖^2 : ℝ) * testedFlux ψ P g (φ x) := by
  rw [testedFlux_eq,testedFlux_eq,testLogForm_pullback ψ (fun i => P i.succ) g φ x axis hψ hg hφ,
    invariantForm_pullback P g φ x axis hg hφ, top_form_change,top_form_change,map_mul]
  have e (z : ℂ) : z * conj z = ((‖z‖^2 : ℝ) : ℂ) := by rw [Complex.mul_conj,← Complex.sq_norm]
  rw [← e]
  change logHeight (P 0) g (φ x) * _ * _ = _
  ring

end EAC.ResultI.StrictCone
end
