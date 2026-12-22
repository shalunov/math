module
public import StrictRealBaseContinuation15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Freeze15
open Hol Return14
variable {n:ℕ} {V:Set (Point n)}
def scaleWeights (h:WeightedContact V) (j:Fin n):ℕ:=if j∈h.slow then h.a else h.b
def restored (h:WeightedContact V) (t:ℂ) (b:Vec 2):Vec n:=
  addMap h.H (fun j=>h.s (t,b) j/t^(scaleWeights h j))
def rowRead (h:WeightedContact V):Fin 2→Row n:=![h.P.row h.i-h.P.row h.j,h.Q.row h.l-h.Q.row h.r]
theorem rowRead_at (h:WeightedContact V) (b:Vec 2) (bO:b∈h.O):
    ∀ᶠ t:ℂ in 𝓝 0,∀j:Fin 2,lin (rowRead h j) (h.s (t,b))=b j:=by
  filter_upwards [h.inverse b bO] with t ht j;fin_cases j
  · exact ht.1
  · exact ht.2

theorem lin_analytic {E:Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (r:Row n) {f:E→Vec n} {p:E}
    (a:∀i,AnalyticAt ℂ (fun x=>f x i) p):AnalyticAt ℂ (fun x=>lin r (f x)) p:=
  Finset.univ.analyticAt_fun_sum fun i _=>analyticAt_const.fun_mul (a i)

theorem restored_pole (h:WeightedContact V) {r:ℝ} {b:Vec 2}
    (an:∀t∈ball (0:ℂ) r,AnalyticAt ℂ h.s (t,b)) (i:Fin n):
    PoleOn r (fun t=>restored h t b i):=by
  let R:=rowPolynomial (h.H i)
  have eq:(fun t=>restored h t b i)=(fun t=>eval (fun j=>h.s (t,b) j/t^(scaleWeights h j)) R):=by
    funext t;simp only [R,eval_row];rfl
  rw [eq];apply PoleOn.poly _ (poly_eval R)
  intro j;apply PoleOn.div_time;intro t ht
  let π:=ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) j
  exact (π.analyticAt _).comp ((an t ht).comp (f:= fun t:ℂ=>(t,b)) (analyticAt_id.prod analyticAt_const))

theorem parameter_poly (h:WeightedContact V) (t:ℂ) (nt:t≠0) (b:Vec 2) (i:Fin 2):
    let Q:=∑j,C ((rowRead h i j:ℂ)*t^(scaleWeights h j))*rowPolynomial (h.U j)
    eval (restored h t b) Q=lin (rowRead h i) (h.s (t,b)):=by
  dsimp only
  have k:addMap h.U (restored h t b)=(fun j=>h.s (t,b) j/t^(scaleWeights h j)):=by
    unfold restored;rw [←add_comp,h.right,add_one]
  simp only [map_sum,map_mul,eval_C,eval_row,lin]
  refine Finset.sum_congr rfl fun j _=>?_
  have e:=congrFun k j
  change lin (h.U j) (restored h t b)=_ at e
  change _*lin (h.U j) (restored h t b)=_
  rw [e];field_simp

/-- A genuine uniform two-variable box: the old onBase hypothesis only
tested positive real t, with its bound allowed to depend on b. We recover
the full complex fixed-scale chart and its explicit regular inverse. -/
theorem actual_contact_sheet (pr:ClosedPrime (addClosure V)) (h:WeightedContact V) (onB:h.onBase)
    (p:Vec 2) (pO:p∈h.O):
    ∃r:ℝ,0<r ∧ ∀t∈ball (0:ℂ) r,t≠0→
      (∀i,AnalyticAt ℂ (fun b=>restored h t b i) p) ∧
      (∀ᶠ b in 𝓝 p,restored h t b∈addClosure V) ∧ ∃Q:Fin 2→MvPolynomial (Fin n) ℂ,
        ∀i,(fun b=>eval (restored h t b) (Q i))=ᶠ[𝓝 p](fun b=>b i):=by
  obtain ⟨r,rp,an⟩:=physical_product_near (h.hol p pO)
  refine ⟨r,rp,?_⟩
  intro t ht nt
  have coord (j:Fin n) (s:ℂ) (hr:s∈ball 0 r) (b:Vec 2) (hb:b∈ball p r):
      AnalyticAt ℂ (fun u:ℂ×Vec 2=>h.s u j) (s,b):=
    ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) j).analyticAt _).comp (an s hr b hb)
  refine ⟨?_,?_,fun i=>∑j,C ((rowRead h i j:ℂ)*t^(scaleWeights h j))*rowPolynomial (h.U j),?_⟩
  · intro j;apply lin_analytic (h.H j)
    intro i
    exact ((coord i t ht p (mem_ball_self rp)).comp (f:=fun b:Vec 2=>(t,b)) (analyticAt_const.prod analyticAt_id)).div_const
  · filter_upwards [ball_mem_nhds p rp,h.openO.mem_nhds pO] with b hb bO
    apply base_from_real pr _ rp (fun i=>restored_pole h (fun s hs=>an s hs b hb) i) _ t ht nt
    exact onB b bO
  intro i
  filter_upwards [ball_mem_nhds p rp,h.openO.mem_nhds pO] with b hb bO
  rw [parameter_poly h t nt]
  have a:AnalyticOnNhd ℂ (fun u=>lin (rowRead h i) (h.s (u,b))) (ball (0:ℂ) r):=by
    intro s hs;apply lin_analytic;intro j
    exact (coord j s hs b hb).comp (f:=fun u:ℂ=>(u,b)) (analyticAt_id.prod analyticAt_const)
  have e: (fun u:ℂ=>lin (rowRead h i) (h.s (u,b)))=ᶠ[𝓝 0](fun _=>b i):=(rowRead_at h b bO).mono fun _ hs=>hs i
  exact a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball 0 r).isPreconnected (mem_ball_self rp) e ht

end EAC.ResultI.StrictCone.Freeze15
end
