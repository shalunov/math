module
public import WeightedAbsSlice15
public import WeightedContinuousWall15
public import WeightedPrescribedCycle15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem cylinder_cycle_data {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i))):
    let π:=fun (x:Vec n) i=>eval x (P i)
    Nonempty (TraceBank S π) ∧ CycleClosed S π ∧ CycleClosed (cylinder S) (cylProjection π):=by
  intro π
  obtain ⟨D,_,⟨x,xs,good⟩,atlas⟩:=prescribed_projection_atlas S pr up P dom
  refine ⟨partition_frame_base S π ⟨π x,atlas _ good⟩,prescribed_closed_coefficients S pr up P dom,?_⟩
  let Q:Fin 3→Normal14.BP (n+1):=Fin.cons (X 0) (fun j=>rename Fin.succ (P j))
  have eq:(fun (y:Vec (n+1)) j=>eval y (Q j))=cylProjection π:=by
    funext y j;refine Fin.cases ?_ (fun i=>?_) j
    · simp [Q,cylProjection]
    · simp [Q,cylProjection,eval_rename];rfl
  have d:Dominant (cylinder S) (fun y j=>eval y (Q j)):=eq.symm ▸ cylinder_dominant dom
  exact eq ▸ prescribed_closed_coefficients (cylinder S) (cylinder_prime pr) (cylinder_dim_upper up) Q d

def absHessian (S:Set (Vec (n+1))) (π:Vec (n+1)→Vec 3) (f:Vec (n+1)→ℂ)
    (A:I→Vec (n+1)→L[ℂ]ℂ) (B:J→Vec (n+1)→L[ℂ]ℂ):ℂ:=
  ∑j,∑i,wallCurrent S π (fun _:Fin 1=>X i) (fun _:Fin 1=>X j) (fun y=>timeAbs y*leviCoeff i j f y) A B

/-- Exact singular-current slice identity with the unsmoothed absolute value
and BOTH Newton fans unsmoothed. The spatial projection is any prescribed
dominant polynomial pair; current closedness is derived, not postulated. -/
theorem abs_hessian_slice {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (f:Vec (n+1)→ℂ) (fs:Smooth f) (fc:HasCompactSupport f) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a:I→ℝ) (b:J→ℝ):
    let π:=fun (x:Vec n) i=>eval x (P i)
    absHessian (cylinder S) (cylProjection π) f (displace A a) (displace B b)=
      (1/2:ℂ)*(∫t:ℝ,wallCurrent S π emptyRows emptyRows (f∘timePair (t:ℂ)) A B):=by
  intro π
  obtain ⟨⟨bank⟩,cl,cc⟩:=cylinder_cycle_data pr up P dom
  let V:=cylinder S;let σ:=cylProjection π;let A':=displace A a;let B':=displace B b
  let act:=fun m=>hessTest V σ timeAbs f (wall A' (width m)) (wall B' (width m))
  have h (j i:Fin (n+1)):=wall_current_abs_limit (cylinder_prime pr) (cylinder_dim_upper up) σ cc
      (fun _:Fin 1=>X i) (fun _:Fin 1=>X j) A' B' _ (leviCoeff_smooth i j fs) (leviCoeff_compact i j fc)
      width width width_pos width_pos width_lim width_lim
  have lhs:Tendsto act atTop (𝓝 (absHessian V σ f A' B')):=
    tendsto_finsetSum _ fun j _=>tendsto_finsetSum _ (fun i _=>h j i)
  have rhs:=(slice_wall_limit pr up bank cl f fs fc A B width width width_pos width_pos width_lim width_lim).const_mul (1/2:ℂ)
  have ub (m):width m≤1:=by unfold width;apply (div_le_iff₀ (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) m]
  apply tendsto_nhds_unique lhs (rhs.congr fun m=>?_)
  exact (displaced_abs_hessian pr up π cc f fs fc A B a b (width_pos _) (ub _) (width_pos _) (ub _)).symm

theorem abs_hessian_zero_of_surface_zero {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a:I→ℝ) (b:J→ℝ)
    (zero:∀h:Vec n→ℂ,Smooth h→HasCompactSupport h→wallCurrent S (fun x i=>eval x (P i)) emptyRows emptyRows h A B=0)
    (f:Vec (n+1)→ℂ) (fs:Smooth f) (fc:HasCompactSupport f):
    absHessian (cylinder S) (cylProjection (fun x i=>eval x (P i))) f (displace A a) (displace B b)=0:=by
  rw [abs_hessian_slice pr up P dom f fs fc A B a b]
  have z (t:ℝ):wallCurrent S (fun x i=>eval x (P i)) emptyRows emptyRows (f∘timePair (t:ℂ)) A B=0:=by
    apply zero
    · apply fs.comp;apply contDiff_pi.mpr;intro j;refine Fin.cases contDiff_const (fun i=>?_) j
      exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin n=>ℂ) i).contDiff
    · apply HasCompactSupport.of_support_subset_isCompact (fc.image (continuous_iff_continuousAt.mpr fun y=>(tail_analytic y).continuousAt))
      intro x hx;exact ⟨timePair (t:ℂ) x,subset_closure hx,rfl⟩
  simp only [z,integral_zero,mul_zero]
end EAC.ResultI.Weighted15.Fan
end
