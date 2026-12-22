module
public import WeightedPositiveRealized16
public import WeightedProductDisplacement15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical CompactlySupported ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Fan
variable {n m:ℕ} {I:Type} {J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem MatrixRealization.slab_current {T:ThreeData (n+1) I J} (R:MatrixRealization T)
    (F:Vec (n+1)→ℝ) (fs:ContDiff ℝ ∞ F)(fk:HasCompactSupport F)
    (off:∀y∈tsupport F,tailVec y≠0 ∧ timeIm y≠0):
    (∫y in {z|tailVec z≠0 ∧ timeIm z≠0},F y*R.D 0 y ∂R.μ)=
      (wallCurrent T.V T.π (fun _:Fin 1=>X 0) (fun _=>X 0) (fun x=>(F x:ℂ)) T.A T.B).re:=by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy=>by rw [image_eq_zero_of_notMem_tsupport (fun mem=>hy (off y mem)),zero_mul])]
  rw [R.represents 0 0 (fun x=>(F x:ℂ)) (Complex.ofRealCLM.contDiff.comp fs) (fk.comp_left Complex.ofReal_zero)]
  have eq:(∫x,(F x:ℂ)*R.M 0 0 x ∂R.μ)=((∫x,F x*R.D 0 x ∂R.μ :ℝ):ℂ):=by
    rw [←integral_complex_ofReal]
    apply integral_congr_ae;filter_upwards [R.diagonal 0] with x hx;rw [hx,Complex.ofReal_mul]
  rw [eq,Complex.ofReal_re]

theorem positive_product_displacement {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (e:Fin m↪Fin n) (p:I→Fin m→ℚ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (edge:NewtonWall p i j)
    {K:Type} [Finite K] (avoid:K→Submodule ℝ (Fin m→ℝ)) (proper:∀k,avoid k≠⊤)
    (old:∃f:Vec n→ℂ,Smooth f ∧ HasCompactSupport f ∧
      wallCurrent S (fun x k=>eval x (P k)) emptyRows emptyRows f (binary (blockRow e p i-blockRow e p j)) B≠0)
    (zero:∀h:Vec n→ℂ,Smooth h→HasCompactSupport h→wallCurrent S (fun x k=>eval x (P k)) emptyRows emptyRows h (blockRow e p) B=0):
    ∃v:Fin m→ℝ,(∀k,v∉avoid k) ∧ ∃R:PositiveRealization (displacedThree pr up P dom (blockRow e p) B (rowSpeed p v) 0),
      ZeroWallCurvature R.μ (R.D 0) ∧ (∀j,RowClosed (R.μ.restrict {y|timeIm y≠0}) (fun i=>R.M i j)) ∧
      ∃F:Vec (n+1)→ℝ,ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀y,0≤F y) ∧
        (∀y∈tsupport F,tailVec y≠0 ∧ timeIm y≠0) ∧
        0<(∫y in {z|tailVec z≠0 ∧ timeIm z≠0},F y*R.D 0 y ∂R.μ):=by
  obtain ⟨v,safe,R₀,_,_,F,fs,fk,fn,off,positive⟩:=product_displacement pr up P dom e p B i j edge avoid proper old zero
  obtain ⟨U,late⟩:=exists_ultrafilter_le (atTop:Filter ℕ)
  obtain ⟨R⟩:=(displacedThree pr up P dom (blockRow e p) B (rowSpeed p v) 0).positive_realized U late
  have z:=R.toMatrixRealization.zero_curvature (abs_hessian_zero_of_surface_zero pr up P dom _ _ _ _ zero)
  refine ⟨v,safe,R,z,R.toMatrixRealization.off_wall z,F,fs,fk,fn,off,?_⟩
  rw [R.toMatrixRealization.slab_current F fs fk off,←R₀.slab_current F fs fk off];exact positive
end EAC.ResultI.Weighted15.Fan
end
