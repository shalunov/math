module
public import WeightedMaskIntegral15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

/-- Weak closedness of an arbitrary row of complex measure densities, not
specialized to Newton fans or to a smooth cycle. -/
def RowClosed (μ:Measure (Vec (n+1))) (J:Fin (n+1)→Vec (n+1)→ℂ):Prop:=
  ∀f:Vec (n+1)→ℂ,Smooth f→HasCompactSupport f→(∑i,∫x,dz i f x*J i x ∂μ)=0

theorem row_multiplier (μ:Measure (Vec (n+1))) (J:Fin (n+1)→Vec (n+1)→ℂ) (li:∀i,LocallyIntegrable (J i) μ) (cl:RowClosed μ J)
    (f:Vec (n+1)→ℂ) (fs:Smooth f) (fc:HasCompactSupport f) (h:ℝ→ℝ) (hs:ContDiff ℝ ∞ h):
    (∑i,∫x,(h (timeIm x):ℂ)*(dz i f x*J i x) ∂μ)+
      (-Complex.I/2)*(∫x,((deriv h (timeIm x):ℝ):ℂ)*(f x*J 0 x) ∂μ)=0:=by
  let H:=timeScalar (n:=n) h
  have Hs:Smooth H:=timeScalar_smooth hs
  let φ:=fun x=>H x*f x
  have closed:=cl φ (Hs.mul fs) fc.mul_left
  let A:=fun (i:Fin (n+1)) (x:Vec (n+1))=>H x*(dz i f x*J i x)
  let B:=fun (i:Fin (n+1)) (x:Vec (n+1))=>(dz i H x*f x)*J i x
  have ai (i):Integrable (A i) μ:=by
    have b:= (li i).integrable_smul_left_of_hasCompactSupport (Hs.continuous.mul (dz_smooth i fs).continuous) (compact_dz i _ fc).mul_left
    simpa only [A,Pi.mul_apply,smul_eq_mul,mul_assoc] using b
  have bi (i):Integrable (B i) μ:=(li i).integrable_smul_left_of_hasCompactSupport ((dz_smooth i Hs).continuous.mul fs.continuous) fc.mul_left
  have der (i): (fun x=>dz i φ x*J i x)=fun x=>A i x+B i x:=by
    have d:dz i φ=fun y=>dz i H y*f y+H y*dz i f y:=derivSlot_mul false i Hs fs
    funext x;rw [d];dsimp [A,B];ring
  simp_rw [der] at closed
  have add (i):(∫x,A i x+B i x ∂μ)=(∫x,A i x ∂μ)+(∫x,B i x ∂μ):=integral_add (ai i) (bi i)
  simp only [add,Finset.sum_add_distrib] at closed
  let T:=fun x:Vec (n+1)=>((deriv h (timeIm x):ℝ):ℂ)*(f x*J 0 x)
  have ev (i): (∫x,B i x ∂μ)=if i=0 then (-Complex.I/2)*(∫x,T x ∂μ) else 0:=by
    by_cases yes:i=0
    · subst i;rw [if_pos rfl,←integral_const_mul];apply integral_congr_ae;apply ae_of_all;intro x
      dsimp [B,H,T];rw [dz_timeScalar hs];simp;ring
    · simp [B,H,dz_timeScalar hs,yes]
  simpa only [ev,Finset.sum_ite_eq',Finset.mem_univ,ite_true,A,H,T,timeScalar] using closed
end EAC.ResultI.Weighted15
end
