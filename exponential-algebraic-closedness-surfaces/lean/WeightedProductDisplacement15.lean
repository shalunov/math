module
public import WeightedPhysicalVelocity15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Fan
variable {n m:ℕ} {I:Type} {J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def blockRow (e:Fin m→Fin n) (p:I→Fin m→ℚ) (i:I):Vec n→L[ℂ]ℂ:=∑j,(p i j:ℂ) • ContinuousLinearMap.proj (e j)

theorem blockRow_eval (e:Fin m→Fin n) (p:I→Fin m→ℚ) (i:I) (x:Vec n):
    (blockRow e p i x).im=residueLinear (fun k=>(x (e k)).im) (p i):=by
  simp [blockRow,ContinuousLinearMap.sum_apply,residueLinear_apply,Complex.im_sum,Complex.mul_im]

/-- One true Newton edge of the moving block, arbitrary untouched fixed
fan, original irreducible surface. Select a physical velocity avoiding
any prescribed finite list of proper linear subspaces. Produce the same
finite matrix realization for nonzero time energy AND closedness restricted
away from real time; the strictly positive test also avoids the vertex. -/
theorem product_displacement {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (e:Fin m↪Fin n) (p:I→Fin m→ℚ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (edge:NewtonWall p i j)
    {K:Type} [Finite K] (avoid:K→Submodule ℝ (Fin m→ℝ)) (proper:∀k,avoid k≠⊤)
    (old:∃f:Vec n→ℂ,Smooth f ∧ HasCompactSupport f ∧
      wallCurrent S (fun x k=>eval x (P k)) emptyRows emptyRows f (binary (blockRow e p i-blockRow e p j)) B≠0)
    (zero:∀h:Vec n→ℂ,Smooth h→HasCompactSupport h→wallCurrent S (fun x k=>eval x (P k)) emptyRows emptyRows h (blockRow e p) B=0):
    ∃v:Fin m→ℝ,(∀k,v∉avoid k) ∧ ∃R:MatrixRealization (displacedThree pr up P dom (blockRow e p) B (rowSpeed p v) 0),
      ZeroWallCurvature R.μ (R.D 0) ∧ (∀j,RowClosed (R.μ.restrict {y|timeIm y≠0}) (fun i=>R.M i j)) ∧
      ∃F:Vec (n+1)→ℝ,ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀y,0≤F y) ∧
        (∀y∈tsupport F,tailVec y≠0 ∧ timeIm y≠0) ∧
        0<(∫y in {z|tailVec z≠0 ∧ timeIm z≠0},F y*R.D 0 y ∂R.μ):=by
  obtain ⟨f,fs,fk,hn⟩:=old
  obtain ⟨x₀,nx,choose⟩:=positive_moving_energy pr up P dom (blockRow e p) B i j f fs fk hn
  obtain ⟨v₀,vnear⟩:=physical_velocities p (blockRow e p) (fun x k=>(x (e k)).im) (blockRow_eval e p) i j edge x₀ nx
  obtain ⟨v,⟨mv,face⟩,safe⟩:=velocity_avoid v₀ vnear avoid proper
  obtain ⟨F,Fs,Fk,Fn,off,positive⟩:=choose (rowSpeed p v) mv face
  obtain ⟨R,z,closed⟩:=actual_off_wall pr up P dom (blockRow e p) B (rowSpeed p v) 0 zero
  refine ⟨v,safe,R,z,closed,F,Fs,Fk,Fn,off,?_⟩
  have rep:=R.represents 0 0 (fun x=>(F x:ℂ)) (Complex.ofRealCLM.contDiff.comp Fs) (Fk.comp_left (by simp : ((0:ℝ):ℂ)=0))
  have diag:(∫x,(F x:ℂ)*R.M 0 0 x ∂R.μ)=((∫x,F x*R.D 0 x ∂R.μ : ℝ):ℂ):=by
    rw [←integral_complex_ofReal]
    apply integral_congr_ae;filter_upwards [R.diagonal 0] with x eq;rw [eq,Complex.ofReal_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy=>by rw [image_eq_zero_of_notMem_tsupport (fun mem=>hy (off y mem)),zero_mul])]
  have eq:=congrArg Complex.re (rep.trans diag)
  rw [←show (wallCurrent (cylinder S) _ _ _ _ _ _).re=(∫x,F x*R.D 0 x ∂R.μ) from eq];exact positive
end EAC.ResultI.Weighted15.Fan
end
