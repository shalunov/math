module
public import StrictCurveFrontier16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n:ℕ} {W:Set (Point n)}
def singleArg (a:ℂ):Vec 1:=fun _=>a
theorem singleArg_eta (v:Vec 1):singleArg (v 0)=v:=by funext i;rw [Subsingleton.elim i 0];rfl
theorem curve_cross_germ (fib:Model W 1) (N:Space n) (live:∃w∈Trop W,pairing N w≠0)
    (Q:MvPolynomial (Coord n) ℂ) (good:∃q∈W,eval (coords q) Q≠0) (r:ℝ):
    ∃q∈W,eval (coords q) Q≠0∧amoebaPlane N q=r ∧∃g:ℂ→Vec n,∃x:ℂ,
      g x=q.2 ∧AnalyticAt ℂ g x ∧(∃ᶠz in 𝓝 x,r<pairing N (logvec (g z))) ∧
      (∀ᶠ z in 𝓝 x,z≠0→(q.1,g z)∈W∧eval (coords (q.1,g z)) Q≠0):=by
  classical
  obtain ⟨q,qW,qn,qr,p,lim,pw⟩:=curve_level_boundary fib N live Q good r
  let f(i:Fin n)(v:Vec n):ℂ:=v i
  obtain ⟨S,cov⟩:=global_signed_gen fib f (fun i=>Poly.x i) (fun i=>⟨q,qW,fib.closed.1 _ qW i⟩)
  have pick(l:ℕ):∃c∈(↑S:Set (SignedChart W f 1)),Toric16.embed (p l).2∈c.draw '' closedBall 0 c.rad:=
    by obtain ⟨c,hc,hit⟩:=mem_iUnion₂.mp (cov (subset_closure ⟨_,⟨p l,(pw l).1,rfl⟩,rfl⟩));exact ⟨c,hc,hit⟩
  obtain ⟨c,cm,fr⟩:=S.finite_toSet.frequently_exists.mp (show ∃ᶠl in (atTop : Filter ℕ), ∃c∈(↑S:Set (SignedChart W f 1)),Toric16.embed (p l).2∈c.draw '' closedBall 0 c.rad from Frequently.of_forall pick)
  choose j le lifts using fun k:ℕ=>frequently_atTop.mp fr k
  have lift (u:ℕ):∃t∈closedBall 0 c.rad,c.draw t=Toric16.embed (p (j u)).2:=lifts u
  choose t bound hit using lift
  obtain ⟨v,cv,h,mono,vt⟩:=(isCompact_closedBall (0:Vec 1) c.rad).tendsto_subseq bound
  have jt:Tendsto (fun u=>j (h u)) atTop atTop:=(tendsto_atTop_mono le tendsto_id).comp mono.tendsto_atTop
  have inside:v∈ball 0 (2*c.rad):=closedBall_subset_ball (by linarith [c.positive]) cv
  have eq:c.draw v=Toric16.embed q.2:=by
    apply tendsto_nhds_unique ((cube_open c.mask).continuous.continuousAt.comp (c.analytic v inside).continuousAt |>.tendsto.comp vt)
    exact ((embed_continuous.continuousAt.tendsto.comp ((continuous_snd.continuousAt.tendsto.comp lim).comp jt))).congr (fun u=>(hit (h u)).symm)
  have raw:c.g v=flip c.mask q.2:=(cube_open c.mask).injective (eq.trans (cube_torus _ (fib.closed.1 _ qW)).symm)
  have orig:c.orig v=q.2:=by change Toric16.flip _ (c.g v)=_;rw [raw,flip_twice]
  let g:ℂ→Vec n:=c.orig ∘ singleArg
  let x:=v 0
  have idn:g x=q.2:=by simpa only [g,x,Function.comp_apply,singleArg_eta] using orig
  have singAn(a:ℂ):AnalyticAt ℂ singleArg a:=analyticAt_pi_iff.mpr fun _=>analyticAt_id
  have an:AnalyticAt ℂ g x:=(show AnalyticAt ℂ c.orig (singleArg x) by rw [singleArg_eta];exact c.orig_an _ inside (raw ▸ flip_torus _ (fib.closed.1 _ qW))).comp (singAn x)
  refine ⟨q,qW,qn,qr,g,x,idn,an,?_,?_⟩
  · let seq(u:ℕ):ℂ:=t (h u) 0
    have lt:Tendsto seq atTop (𝓝 x):=(continuous_apply 0).continuousAt.tendsto.comp vt
    apply lt.frequently
    apply Frequently.of_forall;intro u
    have e:c.g (t (h u))=flip c.mask (p (j (h u))).2:=(cube_open c.mask).injective ((hit (h u)).trans (cube_torus _ (fib.closed.1 _ (pw _).1)).symm)
    have ge:g (seq u)=(p (j (h u))).2:=by change Toric16.flip _ (c.g (singleArg _))=_;rw [singleArg_eta,e,flip_twice]
    change r<pairing N (logvec (g (seq u)));rw [ge];exact (pw _).2.2
  · have q0:eval (coords (q.1,g x)) Q≠0:=by rw [idn];exact qn
    have qt:ContinuousAt (fun z=>eval (coords (q.1,g z)) Q) x:=(eval_cont Q).continuousAt.comp (continuousAt_pi.mpr (fun i=>by cases i with | inl j=>exact continuousAt_const | inr j=>exact (continuous_apply j).continuousAt.comp an.continuousAt))
    have vin:∀ᶠz in 𝓝 x,singleArg z∈ball 0 (2*c.rad):=(singAn x).continuousAt.tendsto.eventually (isOpen_ball.mem_nhds (singleArg_eta v ▸ inside))
    filter_upwards [qt.eventually_ne q0,vin] with z nz iz az
    obtain ⟨w,wm,ew⟩:=(c.genuine _ iz (fun _=>az)).2
    obtain ⟨b,fb⟩:=fib.fixed;exact ⟨(show w=(q.1,g z) from Prod.ext ((fb _ wm).trans (fb _ qW).symm) ew) ▸ wm,nz⟩
end EAC.ResultI.Phase15
end
