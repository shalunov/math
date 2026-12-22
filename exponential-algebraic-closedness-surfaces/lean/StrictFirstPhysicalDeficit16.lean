module
public import StrictFirstPrintedGerm16
@[expose] public section
noncomputable section
set_option maxHeartbeats 600000
open Set Filter Topology Algebra Polynomial Matrix Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.Clock Leaf16.First Leaf16.Spread Wronskian16 EACJensen16.OldGrowth Divisor16
variable {K:Type}[Field K][Algebra ℂ K]{k n:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def IsolatedTrack (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(R:ℝ)(c:ℂ)(support:Finset (Row k))(g:Vec 3→ℂ→ℂ):Prop:=
  ∃cut:Ring w,cut≠0 ∧∀ε>0,∃δ>0,∀m:ℕ,∀ᶠt:ℂ in 𝓝[≠]0,∀z∈ball (Freeze15.center v) R,z 0=t→
    exp (-(m:ℝ)*depth t)≤‖atom w c z cut 0‖→
    ∃a∈support,let H:=(First.phase w c z A a 0).re
      (∀i∈support,(First.phase w c z A i 0).re≤H)∧(‖g z 0‖≤exp (H-ε*lineScale w.a t)→
        ∃s∈closedBall (0:ℂ) (exp (-(δ*lineScale w.a t))),g z s=0 ∧analyticOrderAt (g z) s≠⊤)
theorem original_first_deficit (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)
    (A:Rows k n)(ai:Indep A)(ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
    ∃R>0,∃bad:Set ℂ,bad.Countable ∧∀c∉bad,
      (∀f:LaurentOver (baseRing q (noneRows n)) k,f≠0→IsolatedTrack w v A R c f.coeff.support (fun z=>onLine w c z A f)) ∧
      ∀P:LaurentRing (Jfield V) k,P≠0→IsolatedTrack w v A R c P.coeff.support (fun z=>clearedLine w c z A P):=by
  classical
  letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
  obtain ⟨R,rp,peak⟩:=peak_deficit w v A sf wb vi ord
  obtain ⟨l,lp,germ⟩:=printed_line_read (k:=k) hq sf w wb v vi
  obtain ⟨bad,ct,sys⟩:=all_slices sf w wb A ai
  refine ⟨min R l,lt_min rp lp,bad,ct,?_⟩;intro c nc
  have sm:=@ball_subset_ball (Vec 3) _ (Freeze15.center v) _ _ (min_le_left R l)
  have sl:=@ball_subset_ball (Vec 3) _ (Freeze15.center v) _ _ (min_le_right R l)
  constructor
  · intro f fn
    obtain ⟨ρ,pp,G⟩:=germ c
    obtain ⟨P,sp,h,hn,read⟩:=G A f
    have pn:P≠0:=by
      intro e;apply fn;apply AddMonoidAlgebra.ext
      have em:f.coeff.support=∅:=by rw [←sp,e];rfl
      have el:=Finsupp.support_eq_empty.mp em
      exact el
    obtain ⟨d,dn,go⟩:=peak c P ((sys c nc).1 P pn) h hn
    refine ⟨d,dn,?_⟩;intro ε ep;obtain ⟨δ,dp,out⟩:=go ε ep;refine ⟨δ,dp,?_⟩;intro m
    have tail:=((time_separation w.pos 0).2.1.const_mul_atTop dp).eventually (eventually_gt_atTop (-log (4*ρ)))
    filter_upwards [out m,tail,self_mem_nhdsWithin] with t hit rad nt;change t≠0 at nt
    intro z hz eq paid;obtain ⟨a,ha,mx,ne,root⟩:=hit z (sm hz) eq paid
    have pos:0<4*ρ:=by positivity
    have rr:exp (-(δ*lineScale w.a t))<4*ρ:=by rw [←exp_log pos];exact exp_lt_exp.mpr (by linarith)
    have ez:=read z (sl hz) (eq ▸ nt) 0 (mem_ball_self pos) ne
    refine ⟨a,sp ▸ ha,fun i hi=>mx i (sp.symm ▸ hi),?_⟩;intro deficit
    have at0:‖physicalValue w c z A P 0‖≤_:=ez.self_of_nhds ▸ deficit
    obtain ⟨s,ins,nh,zero,isol,_,_⟩:=root ((min_le_left ..).trans at0)
    have eqs:=read z (sl hz) (eq ▸ nt) s (closedBall_subset_ball rr ins) nh
    exact ⟨s,ins,eqs.self_of_nhds ▸ zero,analyticOrderAt_congr eqs ▸ isol⟩
  · intro P pn;obtain ⟨d,dn,go⟩:=peak c P ((sys c nc).1 P pn) 1 one_ne_zero
    refine ⟨d,dn,?_⟩;intro ε ep;obtain ⟨δ,dp,out⟩:=go ε ep;refine ⟨δ,dp,?_⟩;intro m
    filter_upwards [out m] with t hit;intro z hz eq paid
    obtain ⟨a,ha,mx,_,root⟩:=hit z (sm hz) eq paid
    refine ⟨a,ha,mx,?_⟩;intro defic;obtain ⟨s,ins,_,_,_,zero,isol⟩:=root ((min_le_right ..).trans defic);exact ⟨s,ins,zero,isol⟩
end EAC.ResultI.Weighted15.Block16
end

