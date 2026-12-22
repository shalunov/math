module
public import StrictProjectionProduct15
public import StrictJointRegularBlock15
public import StrictAnalyticDivision16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Freeze15
open Rows
variable {d n k h m:ℕ}

theorem normal_axis_unique {f g:Vec (d+1)→ℂ} {p:Vec (d+1)}
    (af:AnalyticAt ℂ f p) (ag:AnalyticAt ℂ g p)
    (eq:∀ᶠz in 𝓝 p,z 0≠0→f z=g z):f=ᶠ[𝓝 p]g:=by
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp (af.eventually_analyticAt.and (ag.eventually_analyticAt.and eq))
  filter_upwards [ball_mem_nhds p rp] with x hx
  let T:Set (Vec (d+1)):={z|Torus z}
  letI : (𝓝[T] x).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp (Weighted15.dense_full_torus _ x)
  have near:f=ᶠ[𝓝[T] x]g:=by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy yt;exact (inside hy).2.2 (yt 0)
  exact tendsto_nhds_unique_of_eventuallyEq ((inside hx).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((inside hx).2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) near

/-- All jointly regular rows of an unscaled physical sheet kill every point
of its analytic leading chart. No fibrewise regularity or a separate choice
of times for different rows is used. -/
theorem regular_kills_lead (X S:Vec (d+1)→Vec n) (b:Vec d) (m:ℕ) (mp:0<m)
    (sa:AnalyticAt ℂ S (boundaryInclusion d b))
    (scale:∀ᶠz in 𝓝 (boundaryInclusion d b),z 0≠0→S z=z 0^m • X z)
    (r:Row n) (hr:RegularRow X (boundaryInclusion d b) r):
    ∀ᶠv in 𝓝 b,lin r (S (boundaryInclusion d v))=0:=by
  obtain ⟨f,af,agree⟩:=hr
  let F:Vec n→L[ℂ]ℂ:=((LinearMap.proj (0:Fin 1)).comp (integralRows (fun _:Fin 1=>r))).toContinuousLinearMap
  have frow (x:Vec n):F x=lin r x:=by
    exact congrFun (integralRows_apply (fun _:Fin 1=>r) x) 0
  have ax:AnalyticAt ℂ (fun z:Vec (d+1)=>z 0) (boundaryInclusion d b):=
    (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (d+1)=>ℂ) 0).analyticAt _
  have eq:=normal_axis_unique (f:=F ∘ S) (g:=fun z=>z 0^m*f z)
    (F.analyticAt _ |>.comp sa) ((ax.pow m).fun_mul af) (by
      filter_upwards [scale,agree] with z sz fz nz
      change F (S z)=_
      rw [sz nz,map_smul,smul_eq_mul,frow,fz nz])
  filter_upwards [((boundaryInclusion d).continuous.continuousAt.tendsto (x:=b)).eventually eq] with v hv
  change F (S (boundaryInclusion d v))=(boundaryInclusion d v 0)^m*f (boundaryInclusion d v) at hv
  simpa [Function.comp_apply,frow,boundaryInclusion_head,zero_pow mp.ne'] using hv

/-- Correct arbitrary complex lifts by the chart derivative, then take real
parts; no reality hypothesis on the entire derivative is needed. -/
theorem physical_flat_surj (A:Rows k n) (H:Rows h n) (hi:Indep H)
    (D:Vec k→Vec n) (split:∀v,integralRows A (D v)=v)
    (kill:∀v,integralRows H (D v)=0):
    Function.Surjective (fun x:(realRows A).ker=>realRows H x.val):=by
  intro y
  obtain ⟨x,xx⟩:=hi (liftWeight y)
  let w:=x-D (integralRows A x)
  have aw:integralRows A w=0:=by simp only [w,map_sub,split,sub_self]
  have hw:integralRows H w=liftWeight y:=by simp only [w,map_sub,kill,sub_zero,integralRows_apply,xx]
  have re {q:ℕ} (B:Rows q n) (i:Fin q):
      realRows B (fun j=>(w j).re) i=(integralRows B w i).re:=by
    simp [realRows_coord,wt,addMap,lin,Complex.mul_re]
  refine ⟨⟨_,funext fun i=>by rw [re,aw];rfl⟩,funext fun i=>?_⟩
  change realRows H (fun j=>(w j).re) i=_
  rw [re,hw];rfl

/-- The *full* holomorphic character block of an ordinary actual sheet is
surjective on its selected real top flat. -/
theorem ordinary_block_surj (A:Rows d n) (X S:Vec (d+1)→Vec n) (b:Vec d)
    (m:ℕ) (mp:0<m) (sa:AnalyticAt ℂ S (boundaryInclusion d b))
    (scale:∀ᶠz in 𝓝 (boundaryInclusion d b),z 0≠0→S z=z 0^m • X z)
    (proj:∀ᶠv in 𝓝 b,addMap A (S (boundaryInclusion d v))=v)
    (B:FullBlock X (boundaryInclusion d b)):
    Function.Surjective (fun x:(realRows A).ker=>realRows B.L x.val):=by
  let s:=S ∘ (boundaryInclusion d)
  have ds:AnalyticAt ℂ s b:=sa.comp ((boundaryInclusion d).analyticAt _)
  have kills:∀ᶠv in 𝓝 b,integralRows B.L (s v)=0:=by
    have all:=Filter.eventually_all.mpr (fun i=>regular_kills_lead X S b m mp sa scale _ (B.regular i))
    filter_upwards [all] with v e;rw [integralRows_apply];exact funext e
  let P:=(integralRows A).toContinuousLinearMap
  let H:=(integralRows B.L).toContinuousLinearMap
  have p:P ∘ s =ᶠ[𝓝 b]id:=by filter_upwards [proj] with v hv;change integralRows A (s v)=v;rw [integralRows_apply];exact hv
  have q:H ∘ s =ᶠ[𝓝 b]fun _=>0:=kills
  have pp:=((P.hasFDerivAt.comp b ds.differentiableAt.hasFDerivAt).congr_of_eventuallyEq p.symm).unique (hasFDerivAt_id b)
  have qq:=((H.hasFDerivAt.comp b ds.differentiableAt.hasFDerivAt).congr_of_eventuallyEq q.symm).unique (hasFDerivAt_const (𝕜:=ℂ) (0:Vec B.h) b)
  exact physical_flat_surj A B.L B.rank (fderiv ℂ s b) (fun v=>congrArg (fun L:Vec d→L[ℂ]Vec d=>L v) pp)
    (fun v=>congrArg (fun L:Vec d→L[ℂ]Vec B.h=>L v) qq)

theorem exact_product_of_ordinary {V W:Set (Point n)} {R} (surf:Surface V) (model:FiberModel V R W)
    (A:Rows 2 n) (active:(RegularFlat W A).Nonempty) (X S:Vec 3→Vec n) (b:Vec 2)
    (m:ℕ) (mp:0<m) (sa:AnalyticAt ℂ S (boundaryInclusion 2 b))
    (scale:∀ᶠz in 𝓝 (boundaryInclusion 2 b),z 0≠0→S z=z 0^m • X z)
    (proj:∀ᶠv in 𝓝 b,addMap A (S (boundaryInclusion 2 v))=v)
    (B:FullBlock X (boundaryInclusion 2 b)):
    actualBase V B.L=productBase (addClosure V) B.h:=
  exact_product_of_flat surf model B.L A active (ordinary_block_surj A X S b m mp sa scale proj B)
end EAC.ResultI.StrictCone.Freeze15
end
