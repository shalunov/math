module
public import StrictSimpleSheet15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix Polynomial Algebra
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.Freeze15 StrictCone.Freeze15.Rows Return14 Normal14
variable {n:ℕ} {V:Set (Point n)}
def pointTime (S:Set (Vec n)) (x:Vec n) (hx:x∈S) (t:ℂ):Polynomial (CoordRing S)→ₐ[ℂ]ℂ:=
  (Polynomial.aeval t).comp (Polynomial.mapAlgHom (atPoint S x hx))
@[simp] theorem pointTime_C (S:Set (Vec n)) (x:Vec n) (hx:x∈S) (t:ℂ) (u:CoordRing S):
    pointTime S x hx t (Polynomial.C u)=atPoint S x hx u:=by simp [pointTime]
@[simp] theorem pointTime_X (S:Set (Vec n)) (x:Vec n) (hx:x∈S) (t:ℂ):
    pointTime S x hx t Polynomial.X=t:=by simp [pointTime]

def chartPoly (w:WeightedContact V) (S:Set (Vec n)) (j:Fin n):Polynomial (CoordRing S):=
  Polynomial.X^(scaleWeights w j)*Polynomial.C ((Ideal.Quotient.mkₐ ℂ (coordIdeal S)) (rowPolynomial (w.U j)))
theorem seen_chart (w:WeightedContact V) (S:Set (Vec n)) (t:ℂ) (nt:t≠0) (y:Vec 2) (mem:restored w t y∈S) (j:Fin n):
    pointTime S _ mem t (chartPoly w S j)=w.s (t,y) j:=by
  have e:addMap w.U (restored w t y)=(fun j=>w.s (t,y) j/t^(scaleWeights w j)):=by unfold restored;rw [←add_comp,w.right,add_one]
  simp only [chartPoly,map_mul,map_pow,pointTime_X,pointTime_C]
  have atp:atPoint S _ mem ((Ideal.Quotient.mkₐ ℂ (coordIdeal S)) (rowPolynomial (w.U j)))=lin (w.U j) (restored w t y):=by
    change MvPolynomial.aeval _ (rowPolynomial _)=_
    rw [MvPolynomial.aeval_eq_eval,eval_row]
  rw [atp,show lin (w.U j) (restored w t y)=_ from congrFun e j]
  field_simp

def paramPoly (w:WeightedContact V) (S:Set (Vec n)):Fin 3→Polynomial (CoordRing S):=
  Fin.cons Polynomial.X (fun i:Fin 2=>∑j,algebraMap ℂ _ ((rowRead w i j):ℂ)*chartPoly w S j)

theorem joint_parameters (w:WeightedContact V) (v:Fin 2→ℝ) (hy:imagCenter v∈w.O):
    ∀ᶠ z in 𝓝 (center v),∀i,lin (rowRead w i) (w.s (unpack z))=z i.succ:=by
  let p:=imagCenter v
  obtain ⟨r,rp,an⟩:=physical_product_near (w.hol p hy)
  have T:Tendsto unpack (𝓝 (center v)) (𝓝 ((0:ℂ),p)):=unpack_center v ▸ (unpack_an _).continuousAt.tendsto
  filter_upwards [(continuous_fst.tendsto ((0:ℂ),p) |>.comp T).eventually (ball_mem_nhds _ rp),(continuous_snd.tendsto ((0:ℂ),p) |>.comp T).eventually (ball_mem_nhds _ rp),(continuous_snd.tendsto ((0:ℂ),p) |>.comp T).eventually (w.openO.mem_nhds hy)] with z t0 by0 yO i
  let b:=(unpack z).2
  have a:AnalyticOnNhd ℂ (fun t=>lin (rowRead w i) (w.s (t,b))) (ball 0 r):=by
    intro s hs;apply lin_analytic;intro j
    have both:=((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) j).analyticAt _).comp (an s hs b by0)
    exact both.comp (f:=fun u:ℂ=>(u,b)) (analyticAt_id.prod analyticAt_const)
  have eq: (fun u:ℂ=>lin (rowRead w i) (w.s (u,b)))=ᶠ[𝓝 0](fun _=>b i):=(rowRead_at w b yO).mono fun _ hs=>hs i
  exact a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected (mem_ball_self rp) eq t0

theorem physical_simple_equation (surf:Surface V) (w:WeightedContact V) (onB:w.onBase)
    (v:Fin 2→ℝ) (hy:imagCenter v∈w.O) (i:Fin n):
    ∃P:Polynomial (BP 3),P≠0 ∧sheetEq P (fun z=>w.s (unpack z) i) (center v) ∧
      ¬sheetEq P.derivative (fun z=>w.s (unpack z) i) (center v):=by
  let S:=addClosure V
  have pr:ClosedPrime S:=Pivot15.additive_prime surf.1.2.1
  let _ :(coordIdeal S).IsPrime:=coordPrime S pr
  have dim:trdeg ℂ (CoordRing S)≤2:=coordinate_degree S pr (Pivot15.additive_upper surf.2.2.2)
  obtain ⟨P,nz,rel⟩:=polynomial_relation dim (paramPoly w S) (chartPoly w S i)
  apply minimal_sheet;refine ⟨P,nz,?_⟩
  have ha:AnalyticAt ℂ (w.s ∘ unpack) (center v):=(unpack_center v ▸ w.hol _ hy).comp (unpack_an _)
  have hi:=((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i).analyticAt _).comp ha
  apply remove_head_zero ((analytic_height P _).comp (analyticAt_id.prod hi))
  filter_upwards [joint_complex_onBase pr w onB v hy,joint_parameters w v hy] with z mem inv nt
  let τ:=pointTime S _ (mem nt) (z 0)
  have allc (j:Fin n):τ (chartPoly w S j)=w.s (unpack z) j:=seen_chart w S (z 0) nt _ (mem nt) j
  have base:(fun j=>τ (paramPoly w S j))=z:=by
    funext j;cases j using Fin.cases with
    | zero=>exact pointTime_X ..
    | succ l=>simp only [paramPoly,Fin.cons_succ,map_sum,map_mul,AlgHom.commutes,allc];exact inv l
  change height P (z,w.s (unpack z) i)=0
  have eq:=rel τ;simpa only [base,allc] using eq
end EAC.ResultI.Phase15
end
