module
public import WeightedNormalizedPersistent16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14 StrictCone StrictCone.Freeze15
variable {n:ℕ}
def rowFormC (v:Row n):Vec n→L[ℂ]ℂ:=∑j,(v j:ℂ) • ContinuousLinearMap.proj j
@[simp] theorem rowFormC_eq (v:Row n)(x:Vec n):rowFormC v x=lin v x:=by
  simp [rowFormC,lin,ContinuousLinearMap.sum_apply,smul_eq_mul]
theorem row_sub (v y:Row n)(x:Vec n):lin (v-y) x=lin v x-lin y x:=by
  simp [lin,sub_mul,Finset.sum_sub_distrib]
theorem distinct_pairs {I J:Type} {S:Set (Vec n)} (F:I→Vec n→L[ℂ]ℂ)(G:J→Vec n→L[ℂ]ℂ)
    (s:Pairs I J)(dom:Dominant S (truePair F G s)):s.1.1≠s.1.2 ∧ s.2.1≠s.2.2:=by
  constructor
  · intro e
    have h:=dom (fun u=>u 0) (Poly.x 0) (fun x _=>by simp [truePair,e]) (fun _=>1)
    exact one_ne_zero h
  · intro e
    have h:=dom (fun u=>u 1) (Poly.x 1) (fun x _=>by simp [truePair,e]) (fun _=>1)
    exact one_ne_zero h

theorem contact_of_parameter_sheet {V:Set (Point n)}
    (U H:Rows n n)(right:U*H=1)(left:H*U=1)(slow:Set (Fin n))(proper:slow≠univ)(inh:slow.Nonempty)
    (a b:ℕ)(ap:0<a)(gap:a<b)
    (P:BlockEquation (pairMap U '' V) slow ∅)(Q:BlockEquation (pairMap U '' V) slowᶜ slow)
    (s:Pairs (Fin P.m) (Fin Q.m))(di:s.1.1≠s.1.2)(dj:s.2.1≠s.2.2)
    (u:Fin 2→ℝ)(g:ℂ×Vec 2→Vec n)(an:AnalyticAt ℂ g (0,imagCenter u))
    (sheet:∀ᶠw in 𝓝 (0,imagCenter u),truePair (rowFormC∘P.row) (rowFormC∘Q.row) s (g w)=w.2 ∧
      weightedLocus V U (fun i=>if i∈slow then a else b) w.1 (g w))
    (faces:∀ᶠv in 𝓝 u,realFace (rowFormC∘P.row) s.1.1 s.1.2 (g (0,imagCenter v)) ∧
      realFace (rowFormC∘Q.row) s.2.1 s.2.2 (g (0,imagCenter v))):
    ∃h:WeightedContact V,h.onBase:=by
  let z:=imagCenter u
  let tail:Vec 2→ℂ×Vec 2:=fun x=>(0,x)
  have ct:Continuous tail:=continuous_const.prodMk continuous_id
  have ce:Continuous (imagCenter (d:=2)):=continuous_pi fun j=>by unfold imagCenter imagScalar;fun_prop
  have loc:=ct.continuousAt (x:=z) |>.tendsto |>.eventually (an.eventually_analyticAt.and (eventually_eventually_nhds.mpr sheet))
  obtain ⟨O,of_,op,zo⟩:=mem_nhds_iff.mp loc
  have hit:∀ᶠv in 𝓝 u,imagCenter v∈O:=ce.continuousAt.tendsto.eventually (op.mem_nhds zo)
  obtain ⟨E,ef,eo,ue⟩:=mem_nhds_iff.mp (faces.and hit)
  have face1 (v:Fin 2→ℝ) (ev:v∈E):Tie P s.1.1 s.1.2 (g (0,imagCenter v)):=by
    have ff:= (ef ev).1.1
    change _ ∧ _ at ff
    exact ⟨di,by simpa only [Function.comp_apply,rowFormC_eq] using ff.1,fun i=>by simpa only [Function.comp_apply,rowFormC_eq] using ff.2 i⟩
  have face2 (v:Fin 2→ℝ) (ev:v∈E):Tie Q s.2.1 s.2.2 (g (0,imagCenter v)):=by
    have ff:= (ef ev).1.2
    change _ ∧ _ at ff
    exact ⟨dj,by simpa only [Function.comp_apply,rowFormC_eq] using ff.1,fun i=>by simpa only [Function.comp_apply,rowFormC_eq] using ff.2 i⟩
  have ieq (v:Fin 2→ℝ):imagCenter v=(fun j=>Complex.I*(v j:ℂ)):=by funext j;rfl
  let h:WeightedContact V:={
    U:=U,H:=H,right:=right,left:=left,slow:=slow,proper:=proper,nonempty:=inh,a:=a,b:=b,pos:=ap,gap:=gap,s:=g,
    O:=O,openO:=op,box:=E,openBox:=eo,realInput:=⟨u,ue⟩,inside:=fun v ev=>(ef ev).2,hol:=fun w hw=>(of_ hw).1,
    P:=P,Q:=Q,i:=s.1.1,j:=s.1.2,l:=s.2.1,r:=s.2.2,
    first:=fun v hv=>by rw [←ieq v];exact face1 v hv,
    second:=fun v hv=>by rw [←ieq v];exact face2 v hv,
    inverse:=by
      intro w ow
      have move:Tendsto (fun t:ℂ=>(t,w)) (𝓝 0) (𝓝 (tail w)):=continuousAt_id.prodMk continuousAt_const
      filter_upwards [move.eventually (of_ ow).2] with t ht
      exact ⟨by simpa [truePair,row_sub] using congrFun ht.1 0,by simpa [truePair,row_sub] using congrFun ht.1 1⟩}
  refine ⟨h,contact_onBase_of_closed h ?_⟩
  intro w hw
  have move:Tendsto (fun t:ℝ=>((t:ℂ),w)) (𝓝[>] 0) (𝓝 (tail w)):=by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa only [tail,Complex.ofReal_zero] using ((Complex.continuous_ofReal.continuousAt (x:=0)).prodMk (continuousAt_const (y:=w))).tendsto
  exact (move.eventually (of_ hw).2).mono (fun _ hw=>hw.2)
end EAC.ResultI.Weighted15.Fan
end
