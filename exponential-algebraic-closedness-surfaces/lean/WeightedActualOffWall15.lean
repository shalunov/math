module
public import WeightedRealizedMatrix15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem MatrixRealization.zero_curvature {T:ThreeData (n+1) I J} (R:MatrixRealization T)
    (zero:∀f:Vec (n+1)→ℂ,Smooth f→HasCompactSupport f→absHessian T.V T.π f T.A T.B=0):
    ZeroWallCurvature R.μ (R.D 0):=by
  intro ρ rs rc
  let f:=fun x=>(ρ x:ℂ)*(ρ x:ℂ)
  have fs:Smooth f:=rs.mul rs
  have fc:HasCompactSupport f:=(rc.comp_left Complex.ofReal_zero).mul_left
  let p:=fun _:Fin 1=>(X 0:Normal14.BP (n+1))
  have e (m):(wallCurrent T.V T.π p p (curvTest (width m) f) T.A T.B)=
      ((∫x,thinKernel absKernel (width m) (timeIm x)*((ρ x)^2*R.D 0 x) ∂R.μ):ℝ):=by
    rw [R.represents 0 0 _ (curvTest_smooth _ fs) (curvTest_compact _ fc),←integral_complex_ofReal]
    apply integral_congr_ae;filter_upwards [R.diagonal 0] with x hx
    dsimp only [curvTest,f];rw [hx];push_cast;ring
  have l:=curvature_limit T.prime T.upper T.π T.closed f fs fc T.A T.B width width_pos width_lim
  rw [zero f fs fc] at l
  have re:=Complex.continuous_re.continuousAt.tendsto.comp (l.const_mul (2:ℂ))
  change Tendsto (fun m=>(2*((1/2:ℂ)*wallCurrent T.V T.π p p (curvTest (width m) f) T.A T.B)).re) atTop (𝓝 ((2:ℂ)*0).re) at re
  simpa only [←mul_assoc,show (2:ℂ)*(1/2)=1 by norm_num,one_mul,mul_zero,Complex.zero_re,e,Complex.ofReal_re] using re

theorem MatrixRealization.off_wall {T:ThreeData (n+1) I J} (R:MatrixRealization T)
    (z:ZeroWallCurvature R.μ (R.D 0)):
    ∀j,RowClosed (R.μ.restrict {x|timeIm x≠0}) (fun i=>R.M i j):=
  off_wall_matrix_closed R.μ R.M R.D R.Mlocal R.Dlocal R.closed R.diagonal
    (fun i j=>(R.minor i j).mono fun x hx=>⟨R.Dnon _ _,R.Dnon _ _,hx⟩) z

def displacedThree {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a:I→ℝ) (b:J→ℝ):ThreeData (n+1) I J where
  V:=cylinder S
  prime:=cylinder_prime pr
  upper:=cylinder_dim_upper up
  π:=cylProjection (fun x i=>eval x (P i))
  closed:=(cylinder_cycle_data pr up P dom).2.2
  A:=displace A a
  B:=displace B b

/-- Applied to the original prime surface and arbitrary actual displacements.
If the original wall current vanishes, its displaced threefold current has an
actual simultaneous matrix representation that remains closed off real time. -/
theorem actual_off_wall {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a:I→ℝ) (b:J→ℝ)
    (zero:∀h:Vec n→ℂ,Smooth h→HasCompactSupport h→wallCurrent S (fun x i=>eval x (P i)) emptyRows emptyRows h A B=0):
    ∃R:MatrixRealization (displacedThree pr up P dom A B a b),ZeroWallCurvature R.μ (R.D 0) ∧
      ∀j,RowClosed (R.μ.restrict {x|timeIm x≠0}) (fun i=>R.M i j):=by
  obtain ⟨U,late⟩:=exists_ultrafilter_le (atTop:Filter ℕ)
  obtain ⟨R⟩:=(displacedThree pr up P dom A B a b).realized U late
  have z:=R.zero_curvature (abs_hessian_zero_of_surface_zero pr up P dom A B a b zero)
  exact ⟨R,z,R.off_wall z⟩
end EAC.ResultI.Weighted15.Fan
end
