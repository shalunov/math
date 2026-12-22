module
public import StrictHereditaryFlags16
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix
open scoped Classical
namespace EAC.ResultI.Toric16.General16
open StrictCone StrictCone.Star16
variable {d:ℕ} {W V:Set (Point (d+2))} {R:Point (d+2)→Prop} {X:Set (Vec (d+2))}

/-- The single-divisor trace input, using the genuine regular compact cover
only in the analytic one-divisor proof, is enough for the original EAC
GoodDirection. In particular lower strata need neither SNC coordinates nor
an EAC-specific FiberModel. -/
theorem goodDirection_of_trace (trace:TraceFace (d+2)) (fib:FiberModel V R W)
    (hx:InitialComponent V X) (ft:FiberTest W X):GoodDirection W X:=by
  obtain ⟨B,t,O,s,op,hy,br,rk,sub,_,_,th⟩:=fiber_test_on_tangent hx ft
  let H:=chartTangent s (imaginaryBase t)
  obtain ⟨P,hP⟩:=quotient_volume H rk
  obtain ⟨w,hw,_,_,p,b,ab,m,inj,dis⟩:=generic_complementary_log_tangent fib H rk th
    (fun i:Empty=>nomatch i) (by intro i;exact nomatch i)
  have model:Model W d:=by simpa using Model.of_fiber fib
  have dim:=model.codim.2
  have live:=live_of_tangent fib.closed P w hw b p ab m (volume_on_tangent P hP _ inj dis)
  obtain ⟨C,dn,U,uo,un,into⟩:=flags trace d W model (codim_cover dim) P live
  have trans:=quotient_injective_of_order_det H P hP.ge C dn
  have ci:Function.Injective (integralRows C):=fun x y eq=>trans (congrArg H.mkQ eq)
  have ri:Function.Injective (realRows C):=by
    intro a b eq
    have e:=ci ((rows_lift C a).trans ((congrArg liftWeight eq).trans (rows_lift C b).symm))
    exact funext fun j=>Complex.ofReal_injective (congrFun e j)
  let L:=realRows C
  let f:=L.rangeRestrict
  obtain ⟨x,hx'⟩:=un
  obtain ⟨z,hz⟩:=(LinearMap.range_eq_top.mp L.range_rangeRestrict) x
  obtain ⟨A,hi,active,flat⟩:=top_flat_of_patch dim L ri (f ⁻¹' U) (uo.preimage f.continuous_of_finiteDimensional) ⟨z,by change L.rangeRestrict z∈U;rw [hz];exact hx'⟩
    (fun v hv=>into (f v) hv)
  let F:=(integralRows A).comp H.subtype
  have ker:(integralRows A).ker≤(integralRows C).range:=ker_le_complex_range A C flat.le
  have fi:Function.Injective F:=by
    apply (injective_iff_map_eq_zero F).mpr
    intro v hv
    obtain ⟨z,hz⟩:=ker (show (v:Vec (d+2))∈(integralRows A).ker from hv)
    have zero:H.mkQ (integralRows C z)=0:=(Submodule.Quotient.mk_eq_zero H).mpr (hz ▸ v.property)
    have zz:z=0:=trans (zero.trans (map_zero (H.mkQ.comp (integralRows C))).symm)
    apply Subtype.ext;change (v:Vec (d+2))=0;exact hz.symm.trans (by rw [zz,map_zero])
  have dims:finrank ℂ H=finrank ℂ (Vec 2):=by simpa using rk
  have onto:Function.Surjective F:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp fi
  have all:H.map (integralRows A)=⊤:=by simpa [F,LinearMap.range_comp] using LinearMap.range_eq_top.mpr onto
  refine ⟨A,hi,projected_dominance hx.2.1 hx.2.2.2.2.2 ?_,active⟩
  apply top_unique;rw [←all];exact Submodule.map_mono sub
end EAC.ResultI.Toric16.General16
end
