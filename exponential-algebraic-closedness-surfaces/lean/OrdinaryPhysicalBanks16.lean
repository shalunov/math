module
public import OrdinaryRationalFace16
public import StrictBuiltBanks15
@[expose] public section
noncomputable section
open Set Filter Topology Module
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Count.HP Return14 Phase15 Freeze15 Freeze15.Rows FlatSlice16 Tropical
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}
namespace OrdinaryPath
variable (T:OrdinaryPath C Γ)
def arc (t:ℝ):Vec 3:=pathArg L.m T.K C.v t (T.g t)
def rho (t:ℝ):WeightCone (n-B.h):=realVector (addMap F.S (L.physical (C.G (T.arc t))))
def shift:ℝ→Vec (n-B.h+1):=realShift (fun t=>negHead (T.rho t))
def normMap:WeightCone (n-B.h)→L[ℝ]WeightCone (finrank ℝ C.read.ker):=
  let b:C.read.ker≃L[ℝ]WeightCone (finrank ℝ C.read.ker):=(Module.finBasis ℝ C.read.ker).equivFun.toContinuousLinearEquiv
  b.toContinuousLinearMap.comp (C.N.codRestrict C.read.ker T.nk).toContinuousLinearMap
theorem rho_eq:T.realC=ᶠ[atTop]T.rho:=by filter_upwards [T.real_eq,T.actual] with t a e;rw [a,e];rfl
theorem clock:∀ᶠt:ℝ in atTop,T.arc t 0=(t:ℂ)⁻¹:=.of_forall (fun t=>by simp [arc,pathArg,plotPoint])
theorem visible_real:∀ᶠt:ℝ in atTop,(Real.log t)⁻¹ • T.realC t∈visibleLocus Γ T.normMap:=by
  filter_upwards [T.checked,T.rho_eq,eventually_gt_atTop (1:ℝ)] with t ht eq big
  obtain ⟨v,hv,ee⟩:=ht.2.2
  change Real.log t • v=T.rho t at ee
  rw [eq,←ee,inv_smul_smul₀ (Real.log_pos big).ne'];exact hv
variable {a:ℕ}{base:Set (Vec a)}{τ:Vec 3→CoordRing base→ₐ[ℂ]ℂ}
def freeze (D:LiveBank base (n-B.h) τ (center C.v)):FrozenBank base (n-B.h) τ (center C.v) T.arc T.shift:=by
  let G:=fun t=>negHead (T.realC t)
  have pass:=real_frozen D.data D.h τ (center C.v) D.O1 D.nz T.arc T.near T.clock G (negative_weights T.real_tame)
  let j:=pass.choose
  have ns:=pass.choose_spec.2
  let s:=ns.choose
  have sh:realShift G=ᶠ[atTop]T.shift:=T.rho_eq.mono (fun t h=>congrArg (fun v:WeightCone (n-B.h)=>fun i=>((negHead v i:ℝ):ℂ)) h)
  exact ⟨D.data,D.h,D.order,D.unit,D.O1,j,pass.choose_spec.1,s,ns.choose_spec.2.congr' (sh.mono fun t h=>by rw [h])⟩
theorem freeze_data (D:LiveBank base (n-B.h) τ (center C.v)):(T.freeze D).data=D.data:=rfl
theorem freeze_order (D:LiveBank base (n-B.h) τ (center C.v)):(T.freeze D).order=D.order:=rfl
theorem freeze_unit (D:LiveBank base (n-B.h) τ (center C.v)):(T.freeze D).unit=D.unit:=rfl
theorem freeze_h (D:LiveBank base (n-B.h) τ (center C.v)):(T.freeze D).h=D.h:=rfl
theorem shift_real:∀ᶠ t:ℝ in atTop,(fun j=>(T.shift t j).re)=negHead (Real.log t • ((Real.log t)⁻¹ • T.realC t)):=by
  filter_upwards [T.rho_eq,eventually_gt_atTop (1:ℝ)] with t e big
  rw [smul_inv_smul₀ (Real.log_pos big).ne',e];rfl
theorem shift_im (q:Row (n-B.h+1))(t:ℝ):(lin q (T.shift t)).im=0:=by
  simp [lin,shift,realShift,Complex.mul_im]
end OrdinaryPath
end EAC.ResultI.StrictCone.OrdLift16
end
