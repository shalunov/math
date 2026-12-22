module
public import ECCountClockEliminant16
public import ECCountPhysicalEtale16
public import StrictBasePoleOrder15
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Normal14 Return14 Phase15 StrictCone Freeze15 Freeze15.Rows
variable {n:ℕ}{V:Set (Point n)}
def clockRead (S:Set (Vec n))(p:Polynomial (CoordRing S))(t:ℂ)(x:Vec n):ℂ:=
  ∑i∈p.support,viewPoly S (p.coeff i) x*t^i
theorem clockRead_at (S:Set (Vec n))(p:Polynomial (CoordRing S))(t:ℂ)(x:Vec n)(hx:x∈S):
    clockRead S p t x=pointTime S x hx t p:=by
  unfold clockRead
  simp only [view_at _ _ hx]
  change _=Polynomial.eval t (p.map (atPoint S x hx).toRingHom)
  rw [Polynomial.eval_map,Polynomial.eval₂_eq_sum];rfl
theorem clockRead_pole (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(p:Polynomial (CoordRing (addClosure V))):
    FinitePole (fun z:Vec 3=>clockRead _ p (z 0) (jointPhysical w z)) (center v):=by
  have ci(i):FinitePole (fun z:Vec 3=>viewPoly _ (p.coeff i) (jointPhysical w z)*(z 0)^i) (center v):=
    (FinitePole.polynomial _ (joint_poles w v vi) (repPoly _ (p.coeff i))).mul
      (FinitePole.of_analytic (((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin 3=>ℂ) 0).analyticAt _).fun_pow i))
  have sum (s:Finset ℕ):FinitePole (fun z:Vec 3=>∑i∈s,viewPoly _ (p.coeff i) (jointPhysical w z)*(z 0)^i) (center v):=by
    classical
    induction s using Finset.induction_on with
    | empty=>simpa using (FinitePole.of_analytic (f:=fun _:Vec 3=>(0:ℂ)) (x:=center v) analyticAt_const)
    | insert a s ha ih=>simpa only [Finset.sum_insert ha] using (ci a).add ih
  exact sum p.support
theorem clockRead_witness (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (p:Polynomial (CoordRing (addClosure V)))(pn:p≠0):
    ∃f:BP 3,f≠0 ∧∃h:Polynomial (CoordRing (addClosure V)),∀ᶠz in 𝓝 (center v),z 0≠0→
      MvPolynomial.eval z f=clockRead _ p (z 0) (jointPhysical w z)*clockRead _ h (z 0) (jointPhysical w z):=by
  let S:=addClosure V
  obtain ⟨f,nf,h,eq⟩:=original_clock_eliminant sf w base p pn
  refine ⟨f,nf,h,?_⟩
  filter_upwards [joint_complex_onBase (Pivot15.additive_prime sf.1.2.1) w base v vi,joint_parameters w v vi] with z act inv nt
  let τ:=pointTime S (jointPhysical w z) (act nt) (z 0)
  have allc(j:Fin n):τ (chartPoly w S j)=w.s (unpack z) j:=seen_chart w S (z 0) nt _ (act nt) j
  have ea:(fun j=>τ (paramPoly w S j))=z:=by
    funext j;cases j using Fin.cases with
    | zero=>exact pointTime_X ..
    | succ l=>simp only [paramPoly,Fin.cons_succ,map_sum,map_mul,AlgHom.commutes,allc];exact inv l
  have et:=congrArg τ eq
  have pe:=MvPolynomial.comp_aeval_apply (f:=paramPoly w S) τ f
  rw [ea,MvPolynomial.aeval_eq_eval] at pe
  rw [pe,map_mul] at et
  simpa only [clockRead_at _ _ _ _ (act nt)] using et
end EAC.ResultI.Weighted15.Block16
end
