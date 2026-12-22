module
public import OrdinaryShellInputs16
public import OrdinaryShellCollar16
public import StrictFromFour14
public import StrictOrdinaryLift16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Toric16.General16 OrdLift16
variable {n:ℕ}
theorem OrdinaryShellInputs.six_local (G:OrdinaryShellInputs n)(p:ℂ){ε:ℝ}(ep:0<ε)(shift:ℝ):
    Shell16.SixLocal (μ:=G.μ) G.M (Shell16.spatialRadius (fun _=>1) p ε 1 1 shift) Shell16.timeReal (Shell16.logLinear timeIm):=by
  obtain ⟨c,cn,growth⟩:=G.growth
  apply Shell16.six_local G.loc G.gram G.good _ _ (fun _=>1) (fun _=>1) 1 1 (by decide) (by decide) (fun _=>rfl) p ep shift
  · apply G.energy.congr
    filter_upwards [G.diag 0] with x eq;simp [eq]
  · intro K kc
    obtain ⟨r,hr⟩:=kc.bddAbove_image continuous_norm.continuousOn
    refine ⟨c*r,?_⟩
    filter_upwards [Measure.support_mem_ae (μ:=G.μ)] with x hx
    intro hz;exact (growth x hx).trans (mul_le_mul_of_nonneg_left (hr ⟨tailVec x,hz,rfl⟩) cn)
/-- OrdinaryContact, over precisely the original parameter domain, follows from
the scalar shell contradiction. Ambient dimensions two and three require no
limiting current, as shown by the elementary three-dimensional proof. -/
theorem contact_of_no_shell (h:∀n,¬Nonempty (OrdinaryShellInputs n)):OrdinaryContact:=by
  apply ordinaryContact_iff_from_four.mpr;intro n big V W R X surf strict req fib ic gd
  obtain ⟨d,rfl⟩:∃d,n=d+2:=⟨n-2,by omega⟩
  have m:Model W d:=by simpa using Model.of_fiber fib
  have hd:0<d:=by omega
  by_contra no
  exact h (d+2) (actual_shell_inputs m ⟨0,hd⟩ ic.2.1 ic.2.2.2.2.1 ic.2.2.2.2.2 gd no)
theorem physical_of_no_shell (h:∀n,¬Nonempty (OrdinaryShellInputs n))
    {V W:Set (Point n)}{R}{X}(surf:Surface V)(st:Strict V)(rq:Request V R)
    (fib:FiberModel V R W)(ic:InitialComponent V X)(gd:GoodDirection W X):
    Nonempty (OrdinaryLift V W X):=
  ordinary_lift surf ic (contact_of_no_shell h surf st rq fib ic gd)
end EAC.ResultI.StrictCone.Newton16
end
