module
public import OrdinaryContact16
public import StrictOrdinaryCodedInverse16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Phase15 Freeze15
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
theorem OrdinaryLift.coded_recenter (L:OrdinaryLift V W X)(surf:Surface V):
    ∃L':OrdinaryLift V W X,L'.A=L.A ∧ L'.m=L.m ∧ L'.S=L.S ∧ CodedPuncturedAt L'.S (center L'.v):=by
  have c:=centers_cont (d:=2)
  have ic:Continuous (imagCenter (d:=2)):=continuous_pi fun i=>by unfold imagCenter imagScalar;fun_prop
  have coded:∃ᶠ b in 𝓝 L.v,CodedPuncturedAt L.S (center b):=by
    have all:=inter_near (P:=fun _:WeightCone 2=>True) (v:=L.v) (Filter.Eventually.frequently (Filter.Eventually.of_forall (fun _=>Filter.Eventually.of_forall (fun _=>trivial)))) (L.coded_centers surf)
    exact all.mono fun _ h=>h.2
  obtain ⟨b,code,hol,coord,actual,face,contact⟩:=(coded.and_eventually
    ((c.continuousAt.tendsto.eventually L.hol.eventually_analyticAt).and
    ((c.continuousAt.tendsto.eventually L.coord.eventually_nhds).and
    ((c.continuousAt.tendsto.eventually L.actual.eventually_nhds).and
    ((ic.continuousAt.tendsto.eventually L.face.eventually_nhds).and L.contact.eventually_nhds))))).exists
  let L':OrdinaryLift V W X:={L with v:=b,hol:=hol,coord:=coord,actual:=actual,face:=face,contact:=contact}
  exact ⟨L',rfl,rfl,rfl,code⟩
theorem physical_coded_lift {R}(surf:Surface V)(st:Strict V)(req:Request V R)(model:FiberModel V R W)
    (ic:InitialComponent V X)(ft:FiberTest W X):
    ∃L:OrdinaryLift V W X,CodedPuncturedAt L.S (center L.v):=by
  obtain ⟨L⟩:=Newton16.actual_ordinaryLift surf st req model ic ft
  obtain ⟨L',_,_,_,code⟩:=L.coded_recenter surf
  exact ⟨L',code⟩
end EAC.ResultI.StrictCone.OrdLift16
end
