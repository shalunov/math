module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section


noncomputable section
open Set
open scoped InnerProductSpace

namespace SK.PhysicalRenewal.Mehl

variable {I E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem combination_inner (v : I → E) (w : I → F)
    (h : ∀ i j, ⟪v i,v j⟫_ℝ = ⟪w i,w j⟫_ℝ) (a b : I →₀ ℝ) :
    ⟪Finsupp.linearCombination ℝ v a,Finsupp.linearCombination ℝ v b⟫_ℝ =
      ⟪Finsupp.linearCombination ℝ w a,Finsupp.linearCombination ℝ w b⟫_ℝ := by
  classical
  simp_rw [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,h]

/-- Two actual dense generating families with the same real Gram kernel give
a uniquely prescribed Hilbert isometry. No arbitrary unitary substitution
or unchecked orthogonality/completeness enters the construction. -/
theorem hilbert_isometry_of_gram [CompleteSpace E] [CompleteSpace F]
    (v : I → E) (w : I → F)
    (hv : Dense (↑(Submodule.span ℝ (range v)) : Set E))
    (hw : Dense (↑(Submodule.span ℝ (range w)) : Set F))
    (h : ∀ i j, ⟪v i,v j⟫_ℝ = ⟪w i,w j⟫_ℝ) :
    ∃ U : E ≃ₗᵢ[ℝ] F, ∀ i, U (v i) = w i := by
  classical
  let A := Finsupp.linearCombination ℝ v
  let B := Finsupp.linearCombination ℝ w
  have hn (a : I →₀ ℝ) : ‖A a‖ = ‖B a‖ := by
    have hi := combination_inner v w h a a
    change ⟪A a,A a⟫_ℝ = ⟪B a,B a⟫_ℝ at hi
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hi
    simpa only [Real.sqrt_sq (norm_nonneg (A a)), Real.sqrt_sq (norm_nonneg (B a))] using
      congrArg Real.sqrt hi
  have hker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    rw [← norm_eq_zero, ← hn a, ha, norm_zero]
  let L : LinearMap.range A →ₗ[ℝ] F :=
    ((LinearMap.ker A).liftQ B hker).comp A.quotKerEquivRange.symm.toLinearMap
  have hl (a : I →₀ ℝ) (ha : A a ∈ LinearMap.range A) :
      L ⟨A a,ha⟩ = B a := by
    unfold L
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hlN (a : LinearMap.range A) : ‖L a‖ = ‖a‖ := by
    obtain ⟨b,hb⟩ := a.property
    have hbM : A b ∈ LinearMap.range A := LinearMap.mem_range_self A b
    have ha : (⟨A b,hbM⟩ : LinearMap.range A) = a := Subtype.ext hb
    calc
      ‖L a‖ = ‖L ⟨A b,hbM⟩‖ := congrArg (fun u => ‖L u‖) ha.symm
      _ = ‖B b‖ := congrArg norm (hl b hbM)
      _ = ‖A b‖ := (hn b).symm
      _ = ‖a‖ := congrArg norm hb
  let Lᵢ : LinearMap.range A →ₗᵢ[ℝ] F := ⟨L,hlN⟩
  let inc := (LinearMap.range A).subtypeL
  have hi : DenseRange inc := by
    change Dense (range (fun x : LinearMap.range A => (x:E)))
    rw [Subtype.range_coe_subtype]
    change Dense (↑(LinearMap.range A) : Set E)
    rwa [Finsupp.range_linearCombination]
  have hiu : IsUniformInducing inc := isometry_subtype_coe.isUniformInducing
  let U₀ := Lᵢ.toContinuousLinearMap.extend inc
  have hU (a : LinearMap.range A) : U₀ a = L a := by
    change U₀ (inc a) = _
    exact ContinuousLinearMap.extend_eq _ hi hiu a
  have hUn (a : E) : ‖U₀ a‖ = ‖a‖ := by
    refine hi.induction_on a (isClosed_eq U₀.continuous.norm continuous_norm) (fun x => ?_)
    rw [show inc x = (x:E) by rfl,hU,hlN]
    rfl
  let Uᵢ : E →ₗᵢ[ℝ] F := ⟨U₀.toLinearMap,hUn⟩
  have hm (i : I) : Uᵢ (v i) = w i := by
    let a : I →₀ ℝ := Finsupp.single i 1
    have hA : A a = v i := by simp [A,a,Finsupp.linearCombination_single]
    have hB : B a = w i := by simp [B,a,Finsupp.linearCombination_single]
    change U₀ (v i) = w i
    have hbM : A a ∈ LinearMap.range A := LinearMap.mem_range_self A a
    calc
      U₀ (v i) = U₀ (A a) := congrArg U₀ hA.symm
      _ = L ⟨A a,hbM⟩ := hU ⟨A a,hbM⟩
      _ = B a := hl a hbM
      _ = w i := hB
  have hCL : IsClosed (range Uᵢ) := Uᵢ.isometry.isUniformInducing.isComplete_range.isClosed
  have hBsub : (↑(LinearMap.range B) : Set F) ⊆ range Uᵢ := by
    intro y hy
    obtain ⟨a,ha⟩ := hy
    exact ⟨A a, (hU ⟨A a,⟨a,rfl⟩⟩).trans ((hl a _).trans ha)⟩
  have hBd : Dense (↑(LinearMap.range B) : Set F) := by
    rwa [Finsupp.range_linearCombination]
  have hUniv : (univ : Set F) ⊆ range Uᵢ := by
    rw [← hBd.closure_eq]
    exact closure_minimal hBsub hCL
  exact ⟨LinearIsometryEquiv.ofSurjective Uᵢ (fun y => hUniv (mem_univ y)),hm⟩

#print axioms hilbert_isometry_of_gram

end SK.PhysicalRenewal.Mehl
