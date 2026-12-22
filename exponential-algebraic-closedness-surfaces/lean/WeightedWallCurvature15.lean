module
public import WeightedClosedMatrix15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n r:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem abs_current_error {S:Set (Vec (n+1))} (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec (n+1)→Vec ((r+1)+1)) (cl:CycleClosed S π) (p q:Fin r→Normal14.BP (n+1))
    (A:I→Vec (n+1)→L[ℂ]ℂ) (B:J→Vec (n+1)→L[ℂ]ℂ) (h:Vec (n+1)→ℂ) (hs:Smooth h) (hh:HasCompactSupport h):
    ∃C:ℝ,0≤C ∧ ∀w:ℝ,0<w→‖wallCurrent S π p q (fun y=>absWall w y*h y) A B-
       wallCurrent S π p q (fun y=>timeAbs y*h y) A B‖≤w*C:=by
  obtain ⟨C,cn,b⟩:=abs_test_approximation pr up π cl p q A B h hs.continuous hh
  have ub (m):width m≤1:=by unfold width;apply (div_le_iff₀ (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) m]
  refine ⟨C,cn,fun w wp=>?_⟩
  let g:=fun y=>absWall w y*h y
  have gs:Smooth g:=(absWall_smooth _).mul hs
  have gc:HasCompactSupport g:=hh.mul_left
  have lh:=wall_current_limit S pr up π cl p q g gs gc A B width width width_pos width_pos width_lim width_lim
  have rh:=wall_current_abs_limit pr up π cl p q A B h hs hh width width width_pos width_pos width_lim width_lim
  exact le_of_tendsto' (lh.sub rh).norm (fun m=>b _ _ _ (width_pos m) (ub _) (width_pos m) (ub _) wp)

def curvTest (w:ℝ) (f:Vec (n+1)→ℂ) (y:Vec (n+1)):ℂ:=(thinKernel absKernel w (timeIm y):ℂ)*f y
theorem curvTest_smooth (w:ℝ) {f:Vec (n+1)→ℂ} (fs:Smooth f):Smooth (curvTest w f):=by
  apply ContDiff.mul _ fs
  apply Complex.ofRealCLM.contDiff.comp
  exact contDiff_const.mul (absKernel_smooth.comp (timeIm.contDiff.div_const _))
theorem curvTest_compact (w:ℝ) {f:Vec (n+1)→ℂ} (fc:HasCompactSupport f):HasCompactSupport (curvTest w f):=fc.mul_left

theorem current_curvature_identity {V:Set (Vec (n+1))} (pr:ClosedPrime V) (up:¬AtLeast V id 4)
    (π:Vec (n+1)→Vec 3) (cl:CycleClosed V π) (f:Vec (n+1)→ℂ) (fs:Smooth f) (fc:HasCompactSupport f)
    (A:I→Vec (n+1)→L[ℂ]ℂ) (B:J→Vec (n+1)→L[ℂ]ℂ) {w:ℝ} (wp:0<w):
    (∑j,∑i,wallCurrent V π (fun _:Fin 1=>X i) (fun _:Fin 1=>X j) (fun y=>absWall w y*leviCoeff i j f y) A B)=
       (1/2:ℂ)*wallCurrent V π (fun _:Fin 1=>X 0) (fun _:Fin 1=>X 0) (curvTest w f) A B:=by
  let p:=fun i:Fin (n+1)=>fun _:Fin 1=>(X i:Normal14.BP (n+1))
  have left (i j:Fin (n+1)):=wall_current_limit V pr up π cl (p i) (p j) (fun y=>absWall w y*leviCoeff i j f y) ((absWall_smooth _).mul (leviCoeff_smooth i j fs))
    (leviCoeff_compact i j fc).mul_left A B width width width_pos width_pos width_lim width_lim
  have lhs:=tendsto_finsetSum Finset.univ (fun j _=>tendsto_finsetSum Finset.univ (fun i _=>left i j))
  have rhs:=(wall_current_limit V pr up π cl (p 0) (p 0) _ (curvTest_smooth w fs) (curvTest_compact w fc) A B width width width_pos width_pos width_lim width_lim).const_mul (1/2:ℂ)
  apply tendsto_nhds_unique lhs (rhs.congr fun m=>?_)
  exact (abs_smooth_identity pr up cl f _ _ fs (wall_smooth ..) (wall_smooth ..) fc wp).symm

theorem curvature_limit {V:Set (Vec (n+1))} (pr:ClosedPrime V) (up:¬AtLeast V id 4) (π:Vec (n+1)→Vec 3) (cl:CycleClosed V π)
    (f:Vec (n+1)→ℂ) (fs:Smooth f) (fc:HasCompactSupport f) (A:I→Vec (n+1)→L[ℂ]ℂ) (B:J→Vec (n+1)→L[ℂ]ℂ)
    (w:ℕ→ℝ) (wp:∀m,0<w m) (wl:Tendsto w atTop (𝓝 0)):
    Tendsto (fun m=>(1/2:ℂ)*wallCurrent V π (fun _:Fin 1=>X 0) (fun _:Fin 1=>X 0) (curvTest (w m) f) A B)
      atTop (𝓝 (absHessian V π f A B)):=by
  let p:=fun i:Fin (n+1)=>fun _:Fin 1=>(X i:Normal14.BP (n+1))
  have l (i j:Fin (n+1)):Tendsto (fun m=>wallCurrent V π (p i) (p j) (fun y=>absWall (w m) y*leviCoeff i j f y) A B)
      atTop (𝓝 (wallCurrent V π (p i) (p j) (fun y=>timeAbs y*leviCoeff i j f y) A B)):=by
    obtain ⟨C,cn,b⟩:=abs_current_error pr up π cl (p i) (p j) A B _ (leviCoeff_smooth i j fs) (leviCoeff_compact i j fc)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _:ℕ=>(0:ℝ)) tendsto_const_nhds (by simpa using wl.mul_const C) (fun _=>norm_nonneg _) (fun m=>b _ (wp m))
  exact (tendsto_finsetSum Finset.univ (fun j _=>tendsto_finsetSum Finset.univ (fun i _=>l i j))).congr (fun m=>current_curvature_identity pr up π cl f fs fc A B (wp m))
end EAC.ResultI.Weighted15.Fan
end
