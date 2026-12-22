module
public import StrictCodePrinted16
public import StrictFirstBranchOrder16
public import StrictOriginalRootGeometry16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology Algebra MvPolynomial Metric Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread StrictCone StrictCone.Freeze15 EACJensen16.Raw16 Divisor16 Phase15 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def pencilLift (c u a:ℂ):Plane:=(u-c*a,a)
def pencilEq (c u:ℂ)(x:Plane):ℂ:=x.1+c*x.2-u
def pencilPoly {p n b:ℕ}(c:ℂ):MvPolynomial (Vars (p+1) 3 n b) ℂ:=X (.inr (.inl 1))+C c*X (.inr (.inl 2))-X (.inl 0)
theorem pencil_poly_read {p b:ℕ}(w:WeightedContact V)(H:Rows b n)(i j:Fin b→Fin p)(ps:Vec p)(t c u:ℂ):
    fiberValue (jointPhysical w) H (Fin.succ∘i) (Fin.succ∘j) (Fin.cons u ps) t (pencilPoly c)=pencilEq c u:=by
  funext a;unfold fiberValue value pencilPoly pencilEq;rw [map_sub,map_add,map_mul,eval_X,eval_C,eval_X,eval_X];rfl
theorem pencil_cap (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))
    (A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k)(c:ℂ):
    ∃ε>0,∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧∃O∈𝓝 (Freeze15.center v),IsOpen O ∧∃B:ℕ,
    ∀(t:ℂ),t≠0→‖t‖≤1→∀y:Vec 2,(t,y)∈U→∀u:ℂ,∀(J:Type)[Fintype J](x:J→ℂ),Injective x→
      (∀i,vecClock (t,pencilLift c u (x i))∈O)→(∀i,(t,pairVec (pencilLift c u (x i)))∈U)→
      (∀i,dist (pairVec (pencilLift c u (x i))) y≤ε*‖t‖^w.b)→
      let G:=printedPlane w (noneRows n) A f t∘pencilLift c u
      (∀i,0<(analyticOrderAt G (x i)).toNat)→∑i,(analyticOrderAt G (x i)).toNat≤B:=by
  classical
  obtain ⟨l,H,G₀,_,eq⟩:=pair_pitch (C:=noneRows n) f (0:LaurentOver (baseRing q A) 0)
  have ord(i j)(_:(H*w.H) i j≠0):scaleWeights w j≤w.b:=by unfold scaleWeights;split <;> first|exact w.gap.le|rfl
  let I:Fin l→Fin (l+l):=Fin.castAdd l
  let J₀:Fin l→Fin (l+l):=Fin.natAdd l
  obtain ⟨ε,ep,U,un,op,O,onb,oo,B,cap⟩:=pitch_orders_at_code w v vi code H w.b ord (Fin.succ∘I) (Fin.succ∘J₀) (pencilPoly c) (rename upVar G₀)
  obtain ⟨W,inW,wo,ctr⟩:=_root_.mem_nhds_iff.mp ((w.hol (imagCenter v) vi).eventually_analyticAt)
  refine ⟨ε,ep,U∩W,inter_mem un (wo.mem_nhds ctr),op.inter wo,O,onb,oo,B,?_⟩
  intro t nt bt y uy u J _ x xi xo xu near
  let G:=printedPlane w (noneRows n) A f t
  let G':=G∘pencilLift c u
  let ps:=pitchSlots H (restored w t y)
  let A₀:=pencilLift c u∘x
  have ai:Injective A₀:=fun i j h=>xi (congrArg Prod.snd h)
  have anchor(i:Fin l):(Fin.cons u ps:Vec ((l+l)+1)) ((Fin.succ∘I) i)=addMap H (restored w t y) i:=by simp [I,ps,pitchSlots]
  have bank:=cap t nt bt y uy.1 (Fin.cons u ps) anchor J A₀ ai xo (fun i=>(xu i).1) near
  have first:=pencil_poly_read w H I J₀ ps t c u
  have snd: fiberValue (jointPhysical w) H (Fin.succ∘I) (Fin.succ∘J₀) (Fin.cons u ps) t (rename upVar G₀)=G:=by
    funext a;unfold fiberValue;apply (read_up (jointPhysical w) H I J₀ ps u (vecClock (t,a)) G₀).trans
    have rd:=(eq (jointPhysical w) (restored w t y) (vecClock (t,a))).1
    simpa [G,printedPlane,jointPhysical,unpack,clock_cons,ps,I,J₀] using rd
  dsimp only at bank;rw [first,snd] at bank
  have ana(a:ℂ):AnalyticAt ℂ (pencilLift c u) a:=(analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).prod analyticAt_id
  have test(i:J):AnalyticAt ℂ G' (x i):=by
    have al:AnalyticAt ℂ (fun a=>pairVec (pencilLift c u a)) (x i):=by
      apply AnalyticAt.pi;intro j;fin_cases j
      · exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
      · exact analyticAt_id
    rw [show G' = fixedMark w A (rawSlow A f) t ∘(fun a=>pairVec (pencilLift c u a)) from congrArg (·∘pencilLift c u) (slow_plane_eq w A f t)]
    exact (mark_analytic w nt (inW (xu i).2) A (rawSlow A f)).comp (f:=fun a=>pairVec (pencilLift c u a)) al
  let chart(i:J):FullSmoothAt (pencilEq c u) G (A₀ i):={
    γ:=pencilLift c u,τ:=Prod.snd,coord:=analyticAt_snd,chart:=ana _,
    inverse:=.of_forall fun p (h:pencilEq c u p=0)=>by ext <;> simp [pencilLift,pencilEq] at * <;> linear_combination -h,
    vanish:=by dsimp [pencilEq,A₀,pencilLift];ring,
    hol:=(analyticAt_fst.add (analyticAt_const.mul analyticAt_snd)).sub analyticAt_const,test:=test i}
  obtain ⟨d,non,ats,bd⟩:=bank (fun i=>(chart i).vanish) (fun i=>(chart i).nonident)
  let slot:J ↪ Σj,Fin (ats j).size:=⟨fun i=>⟨i,⟨0,(ats i).nonempty⟩⟩,fun i j h=>congrArg Sigma.fst h⟩
  change (∀i,0<(analyticOrderAt G' (x i)).toNat)→∑i,(analyticOrderAt G' (x i)).toNat≤B
  intro pos;apply bd J slot (fun i=>(analyticOrderAt G' (x i)).toNat) pos
  intro i;let T:PointNormalization (pencilEq c u) (A₀ i):=⟨d i,non i,ats i⟩
  change analyticOrderAt (G∘T.branch ⟨0,(ats i).nonempty⟩) 0=_
  rw [(chart i).branch_order_equal T ⟨0,(ats i).nonempty⟩]
  change analyticOrderAt G' (x i)=_
  exact (ENat.coe_toNat (by intro top;have hi:=pos i;change 0<(analyticOrderAt G' (x i)).toNat at hi;rw [top] at hi;simpa using hi)).symm
end EAC.ResultI.Weighted15.Block16
end



