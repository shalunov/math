module
public import StrictRejectShell16
public import WeightedShellEntries16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped CompactlySupported
namespace EAC.ResultI.Weighted15.Shell16
open StrictCone.Newton16
variable {n:ℕ}
def ordinaryRadius (p:ℕ){ε:ℝ}(ep:0<ε)(shift:ℝ):RadiusLaw n:=
  ⟨fun _=>1,fun _=>1,1,1,by decide,by decide,fun _=>rfl,(p:ℂ),ε,ep,shift⟩
theorem ordinary_d (c:ℝ)(i:Fin (n+1)):motionD (fun _:Fin n=>1) 1 c i=Real.exp c:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · simp [motionD]
theorem ordinary_dilate (c:ℝ)(x:Vec (n+1)):motionScale (fun _:Fin n=>1) 1 c x=(Real.exp c:ℂ) • x:=by
  rw [motion_scale_affine];funext i;simp [affineDiag,coordDil_apply,ordinary_d,smul_eq_mul]
theorem ordinary_entries (Q:OrdinaryShellInputs n)(p:ℕ){ε:ℝ}(ep:0<ε)(shift:ℝ):
    EntryLaws (ordinaryRadius p ep shift) Q.μ Q.M 1:=by
  constructor
  · intro u i j g
    have eq(x:Vec (n+1)):motionShift n u x=x+timeOffset n u:=add_comm ..
    simpa only [eq] using Q.shift i j g u
  · intro c i j g
    have eq(x:Vec (n+1)):(ordinaryRadius (n:=n) p ep shift).dilate c x=(Real.exp c:ℂ) • x:=ordinary_dilate c x
    have di(k:Fin (n+1)):motionD (ordinaryRadius (n:=n) p ep shift).w (ordinaryRadius (n:=n) p ep shift).a c k=Real.exp c:=ordinary_d c k
    rw [di i,di j,show (1+1:ℝ)*c=c+c by ring,Real.exp_add]
    simp only [eq,Complex.ofReal_mul]
    convert Q.scale i j g (Real.exp c) (Real.exp_pos c) using 1 <;> ring
end EAC.ResultI.Weighted15.Shell16
end
