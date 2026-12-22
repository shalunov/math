module
public import StrictAxisExpansion15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.Freeze15
variable {d n K:ℕ}
def rowFun {E:Type*} (q:Row n) (a:Fin n→E→ℂ) (x:E):ℂ:=∑i,(q i:ℂ)*a i x
theorem analytic_row {D:ℕ} (q:Row n) (a:Fin n→Vec D→ℂ) (v:Vec D) (af:∀i,AnalyticAt ℂ (a i) v):
    AnalyticAt ℂ (rowFun q a) v:=Finset.analyticAt_fun_sum _ (fun i _=>analyticAt_const.fun_mul (af i))

structure PrincipalRows (F:Vec (d+1)→Vec n) (v:Vec d) (K:ℕ) where
  cf : Fin K→Fin n→Vec d→ℂ
  rem : Fin n→Vec (d+1)→ℂ
  ac : ∀j i,AnalyticAt ℂ (cf j i) v
  ar : ∀i,AnalyticAt ℂ (rem i) (boundaryInclusion d v)
  eqn : ∀ᶠ z in 𝓝 (boundaryInclusion d v),z 0≠0→∀q:Row n,
    z 0^K*lin q (F z)=(∑j,z 0^j.val*rowFun q (cf j) (tailMap d z))+z 0^K*rowFun q rem z

theorem joint_rows (F:Vec (d+1)→Vec n) (v:Vec d)
    (pole:∀i,FinitePole (fun z=>F z i) (boundaryInclusion d v)):∃K,Nonempty (PrincipalRows F v K):=by
  obtain ⟨K,A,aa,eq⟩:=common_numerator v F pole
  choose a u ac au ex using fun i=>finite_axis_expansion K v (A i) (aa i)
  refine ⟨K,⟨⟨fun j i=>a i j,u,fun j i=>ac i j,au,?_⟩⟩⟩
  filter_upwards [eq,eventually_all.mpr ex] with z ez eqz nz q
  unfold lin rowFun
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (z 0^K) (q _:ℂ) _,ez nz _,eqz _,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  simp_rw [mul_left_comm (q _:ℂ) (z 0^_) _,←Finset.mul_sum]
  rw [Finset.sum_comm];simp_rw [Finset.mul_sum]

def Removable (f:Vec (d+1)→ℂ) (z:Vec (d+1)) := ∃u:Vec (d+1)→ℂ,AnalyticAt ℂ u z ∧
  ∀ᶠ y in 𝓝 z,y 0≠0→f y=u y

theorem exists_row_coefficient {F:Vec (d+1)→Vec n} {v:Vec d} (P:PrincipalRows F v K)
    (q:Row n) (pole:¬Removable (fun z=>lin q (F z)) (boundaryInclusion d v)):
    ∃j:Fin K,¬(rowFun q (P.cf j)=ᶠ[𝓝 v] fun _=>0):=by
  by_contra! none
  apply pole
  refine ⟨rowFun q P.rem,analytic_row _ _ _ P.ar,?_⟩
  have eq:=((tailMap d).continuous.continuousAt (x:=boundaryInclusion d v)).tendsto.eventually (eventually_all.mpr none)
  filter_upwards [P.eqn,eq] with y ey hy nz
  have ee:=ey nz q
  simpa only [hy,mul_zero,Finset.sum_const_zero,zero_add,mul_right_inj' (pow_ne_zero K nz)] using ee
end EAC.ResultI.Phase15
end
