module
public import WeightedWallCurvature15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial CompactlySupportedContinuousMap
open scoped Classical ContDiff CompactlySupported
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def curvCC (w:ℝ) (f:C_c(Vec (n+1),ℝ)):C_c(Vec (n+1),ℝ):=
  ⟨⟨fun x=>thinKernel absKernel w (timeIm x)*f x,
    (continuous_const.mul (absKernel_smooth.continuous.comp (timeIm.continuous.div_const _))).mul f.continuous⟩,f.hasCompactSupport.mul_left⟩

theorem curvCC_eq (w:ℝ) (f:C_c(Vec (n+1),ℝ)):realCC (curvCC w f)=curvTest w (realCC f):=by
  funext x;exact Complex.ofReal_mul _ _

/-- In the contradiction branch the actual time-diagonal limiting positive
measure sees vanishing curvature of the smoothed absolute value. The measure
is common to all widths, all tests and all sequences. -/
theorem actual_time_measure {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a:I→ℝ) (b:J→ℝ)
    (zero:∀h:Vec n→ℂ,Smooth h→HasCompactSupport h→wallCurrent S (fun x i=>eval x (P i)) emptyRows emptyRows h A B=0)
    (U:Ultrafilter ℕ) (late:(U:Filter ℕ)≤atTop):
    let σ:=cylProjection (fun (x:Vec n) i=>eval x (P i));let p:=fun _:Fin 1=>(X 0:Normal14.BP (n+1))
    ∃ν:Measure (Vec (n+1)),ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      (∀g:C_c(Vec (n+1),ℝ),Tendsto (fun m=>(leviAction (cylinder S) σ p p (realCC g) (wall (displace A a) (width m)) (wall (displace B b) (width m))).re) U (𝓝 (∫x,g x ∂ν))) ∧
      ∀g:C_c(Vec (n+1),ℝ),Smooth (realCC g)→∀w:ℕ→ℝ,(∀m,0<w m)→Tendsto w atTop (𝓝 0)→
        Tendsto (fun m=>∫x,thinKernel absKernel (w m) (timeIm x)*g x ∂ν) atTop (𝓝 0):=by
  intro σ p;let V:=cylinder S;let A':=displace A a;let B':=displace B b
  have cc:CycleClosed V σ:=(cylinder_cycle_data pr up P dom).2.2
  obtain ⟨ν,reg,fin,lin,measure⟩:=diagonal_measure (cylinder_prime pr) (cylinder_dim_upper up) σ cc p A' B' U late
  refine ⟨ν,reg,fin,lin,?_⟩;intro g gs w wp wl
  have eq (m):(wallCurrent V σ p p (curvTest (w m) (realCC g)) A' B').re=∫x,thinKernel absKernel (w m) (timeIm x)*g x ∂ν:=by
    have sm:Smooth (realCC (curvCC (w m) g)):=by rw [curvCC_eq];exact curvTest_smooth _ gs
    have h:=measure (curvCC (w m) g) sm
    rw [curvCC_eq] at h;exact h
  have h:=curvature_limit (cylinder_prime pr) (cylinder_dim_upper up) σ cc (realCC g) gs (realCC_compact g) A' B' w wp wl
  have z:absHessian V σ (realCC g) A' B'=0:=abs_hessian_zero_of_surface_zero pr up P dom A B a b zero (realCC g) gs (realCC_compact g)
  rw [z] at h
  have re:=Complex.continuous_re.continuousAt.tendsto.comp (h.const_mul (2:ℂ))
  change Tendsto (fun m=>(2*((1/2:ℂ)*wallCurrent V σ p p (curvTest (w m) (realCC g)) A' B')).re) atTop (𝓝 ((2:ℂ)*0).re) at re
  simpa only [←mul_assoc,show (2:ℂ)*(1/2)=1 by norm_num,one_mul,mul_zero,Complex.zero_re,eq] using re
end EAC.ResultI.Weighted15.Fan
end
