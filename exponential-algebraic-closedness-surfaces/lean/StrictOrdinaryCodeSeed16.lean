module
public import StrictSlowCoordinates16
public import StrictPhysicalCode15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial Algebra
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Normal14 Freeze15 Phase15
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}

theorem OrdinaryLift.own_equation (L:OrdinaryLift V W X) (surf:Surface V) (i:Fin n):
    ∃P:Polynomial (BP 3),P≠0 ∧sheetEq P (fun z=>L.S z i) (center L.v) ∧
      ¬sheetEq P.derivative (fun z=>L.S z i) (center L.v):=by
  let Y:=addClosure V
  have pr:ClosedPrime Y:=Pivot15.additive_prime surf.1.2.1
  let _ :(coordIdeal Y).IsPrime:=coordPrime Y pr
  have dim:trdeg ℂ (CoordRing Y)≤2:=coordinate_degree Y pr (Pivot15.additive_upper surf.2.2.2)
  let vals (j:Fin n):Polynomial (CoordRing Y):=Polynomial.X^L.m * Polynomial.C (variableAt Y j)
  let base:Fin 3→Polynomial (CoordRing Y):=Fin.cons Polynomial.X (rowValue L.A vals)
  obtain ⟨P,nz,rel⟩:=polynomial_relation dim base (vals i)
  apply minimal_sheet;refine ⟨P,nz,?_⟩
  have hi:=((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i).analyticAt _).comp L.hol
  apply remove_head_zero ((analytic_height P _).comp (analyticAt_id.prod hi))
  filter_upwards [L.actual,L.coord] with z hit inv nt
  let τ:=pointTime Y _ (hit nt) (z 0)
  have allc (j:Fin n):τ (vals j)=L.S z j:=by
    simp only [τ,vals,map_mul,map_pow,pointTime_X,pointTime_C,atPoint_var,Pi.smul_apply,smul_eq_mul]
    field_simp [pow_ne_zero _ nt]
  have basez:(fun j=>τ (base j))=z:=by
    funext j;cases j using Fin.cases with
    | zero=>exact pointTime_X ..
    | succ j=>change τ (rowValue L.A vals j)=z j.succ
              simp only [rowValue,map_sum,map_mul,map_intCast,allc]
              exact congrFun inv j
  change height P (z,L.S z i)=0; have eq:=rel τ;simpa only [basez,allc] using eq

theorem OrdinaryLift.coded_centers (L:OrdinaryLift V W X) (surf:Surface V):
    ∀ᶠ c in 𝓝 L.v,∃ᶠ b in 𝓝 c,CodedPuncturedAt L.S (center b):=by
  choose P nz zero sim using L.own_equation surf
  let g (i:Fin n) (z:Vec 3):=height (P i).derivative (z,L.S z i)
  have an (i):AnalyticAt ℂ (g i) (center L.v):=by
    have hi:=((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i).analyticAt _).comp L.hol
    exact (analytic_height (P i).derivative _).comp (f:=fun z=>(z,L.S z i)) (analyticAt_id.prod hi)
  obtain near:=punctured_regular_centers L.v g an sim
  have roots:∀ᶠ z in 𝓝 (center L.v),∀i,height (P i) (z,L.S z i)=0:=eventually_all.mpr zero
  have around:=centers_cont.continuousAt.tendsto.eventually (roots.eventually_nhds.and L.hol.eventually_analyticAt)
  filter_upwards [near,around.eventually_nhds] with c many guard
  apply many.mp;filter_upwards [guard] with b ok good
  apply simple_chart_code L.S _ ok.2 P
  filter_upwards [ok.1,good] with z hz hd nt i
  exact ⟨hz i,hd nt i⟩
end EAC.ResultI.StrictCone.OrdLift16
end
