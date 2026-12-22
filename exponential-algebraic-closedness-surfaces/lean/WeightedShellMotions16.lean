module
public import WeightedCurrentVersion16
public import StrictCompactShellIdentities16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
def motionD (w:Fin n→ℕ) (a:ℕ) (c:ℝ):Fin (n+1)→ℝ:=
  Fin.cons (Real.exp c) (fun i=>(Real.exp (c/a))^w i)
theorem motion_pos (w:Fin n→ℕ)(a:ℕ)(c:ℝ)(i:Fin (n+1)):0<motionD w a c i:=by
  refine Fin.cases (Real.exp_pos _) (fun j=>pow_pos (Real.exp_pos _) _) i
def motionScale (w:Fin n→ℕ) (a:ℕ)(c:ℝ):Vec (n+1) ≃ₜ Vec (n+1):=
  (coordEquiv (fun i=>(motionD w a c i:ℂ)) (fun i=>Complex.ofReal_ne_zero.mpr (motion_pos w a c i).ne')).toHomeomorph
def motionShift (n:ℕ)(u:ℝ):Vec (n+1) ≃ₜ Vec (n+1):=Homeomorph.addLeft (timePair (u:ℂ) 0)

theorem motion_scale_affine (w:Fin n→ℕ)(a:ℕ)(c:ℝ)(x:Vec (n+1)):
    motionScale w a c x=affineDiag 0 (motionD w a c) x:=by
  simp only [affineDiag,zero_add];rfl
theorem motion_shift_affine (u:ℝ)(x:Vec (n+1)):
    motionShift n u x=affineDiag (timePair (u:ℂ) 0) (fun _=>1) x:=by
  change _+x=_+coordDil _ x;congr 1;funext i;simp [coordDil_apply]
theorem tail_scale (w:Fin n→ℕ)(a:ℕ)(c:ℝ)(x:Vec (n+1)):
    tailVec (motionScale w a c x)=weightScale w (Real.exp (c/a):ℂ) (tailVec x):=by
  funext j;change (((Real.exp (c/a))^w j:ℝ):ℂ)*x j.succ=(_^w j)*x j.succ
  rw [Complex.ofReal_pow]
theorem time_scale (w:Fin n→ℕ)(a:ℕ)(c:ℝ)(x:Vec (n+1)):
    (motionScale w a c x) 0=(Real.exp c:ℂ)*x 0:=rfl
theorem tail_shift (u:ℝ)(x:Vec (n+1)):tailVec (motionShift n u x)=tailVec x:=by
  funext j;change (0:ℂ)+x j.succ=x j.succ;simp
theorem time_shift (u:ℝ)(x:Vec (n+1)):(motionShift n u x) 0=(u:ℂ)+x 0:=rfl

theorem scale_maps (w:Fin n→ℕ)(a:ℕ)(c:ℝ):MapsTo (motionScale w a c) (goodCylinder n) (goodCylinder n):=by
  intro x hx
  refine ⟨(tail_scale w a c x).symm ▸ scale_exp_nonzero _ _ hx.1,?_⟩
  change ((motionScale w a c x) 0).im≠0
  rw [time_scale,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero];exact mul_ne_zero (Real.exp_pos c).ne' hx.2
theorem shift_maps (u:ℝ):MapsTo (motionShift n u) (goodCylinder n) (goodCylinder n):=by
  intro x hx
  refine ⟨(tail_shift u x).symm ▸ hx.1,?_⟩
  change ((motionShift n u x) 0).im≠0
  simpa [time_shift] using (show (x 0).im≠0 from hx.2)

theorem spatial_smooth (e:Fin n→ℕ)(p:ℂ){ε:ℝ}(ep:0<ε)(a L:ℕ)(h:ℝ){x:Vec (n+1)}(hx:x∈goodCylinder n):
    ContDiffAt ℝ ∞ (spatialRadius e p ε a L h) x:=by
  exact ((flat_radius_smooth e p ep a L hx.1).comp x
    (ContinuousLinearMap.pi (R:=ℝ) (fun i:Fin n=>ContinuousLinearMap.proj (φ:=fun _:Fin (n+1)=>ℂ) i.succ)).contDiff.contDiffAt).add contDiffAt_const

theorem spatial_motion (w e:Fin n→ℕ)(p:ℂ){ε:ℝ}(ep:0<ε)(a L:ℕ)(ap:0<a)(lp:0<L)(deg:∀i,w i*e i=L)
    (h c:ℝ){x:Vec (n+1)}(hx:x∈goodCylinder n):
    spatialRadius e p ε a L h (motionScale w a c x)=spatialRadius e p ε a L h x+c:=by
  unfold spatialRadius;rw [tail_scale,flat_radius_scale w e L lp deg p _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') ep a hx.1]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_exp]
  field_simp [show (a:ℝ)≠0 by exact_mod_cast ap.ne'];ring

theorem log_motion (w:Fin n→ℕ)(a:ℕ)(c:ℝ){x:Vec (n+1)}(hx:x∈goodCylinder n):
    logLinear timeIm (motionScale w a c x)=logLinear timeIm x+c:=by
  change Real.log (((motionScale w a c x) 0).im)=Real.log ((x 0).im)+c
  rw [time_scale,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Real.log_mul (Real.exp_pos c).ne' (show (x 0).im≠0 from hx.2),Real.log_exp,add_comm]
end EAC.ResultI.Weighted15.Shell16
end
