module
public import ECCountFacetReadout16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ}{J:Type}{W:Set (Point n)}{f:J→Vec n→ℂ}
structure ChartRun (c:SignedChart W f d)(M:ℕ→Space n→L[ℝ]Space d)(r β:Space d) where
  idx:ℕ→ℕ
  cofinal:Tendsto idx atTop atTop
  center:Vec d
  core:center∈closedBall 0 c.rad
  w:ℕ→Vec d
  near:Tendsto w atTop (𝓝 center)
  live:∀i,Torus (w i) ∧ w i∈ball 0 (2*c.rad)
  a:ℕ→Vec n
  logarithm:∀i,expo (a i)=c.orig (w i)
  bounded:∃B:ℝ,0≤B ∧∀i,‖imagVec (a i)‖≤B
  real:Tendsto (fun i=>M (idx i) (realVector (a i))) atTop (𝓝 r)
  imag:Tendsto (fun i=>M (idx i) (imagVec (a i))) atTop (𝓝 β)

theorem continuous_realVector : Continuous (realVector : Vec n→Space n):=continuous_pi (fun i=>Complex.continuous_re.comp (continuous_apply i))
theorem continuous_imagVec : Continuous (imagVec : Vec n→Space n):=continuous_pi (fun i=>Complex.continuous_im.comp (continuous_apply i))

theorem moving_input {k p:ℕ}{M:ℕ→Space p→L[ℝ]Space k}{N:Space p→L[ℝ]Space k}{x:ℕ→Space p}{v:Space p}
    (h:Tendsto M atTop (𝓝 N))(hx:Tendsto x atTop (𝓝 v)):Tendsto (fun i=>M i (x i)) atTop (𝓝 (N v)):=
  (continuous_fst.clm_apply continuous_snd : Continuous (fun z:(Space p→L[ℝ]Space k)×Space p=>z.1 z.2)).continuousAt.tendsto.comp (h.prodMk_nhds hx)

theorem compact_chart_run [Fintype J](C:Finset (SignedChart W f d))
    (cov:compactify (Prod.snd '' W)⊆⋃c∈C,c.draw '' closedBall 0 c.rad)
    (M:ℕ→Space n→L[ℝ]Space d){N:Space n→L[ℝ]Space d}(mt:Tendsto M atTop (𝓝 N))
    {φ:ℕ→ℕ}(pt:Tendsto φ atTop atTop)(y:ℕ→Vec n)(hy:∀ᶠ i in atTop,(0,y i)∈W ∧Torus (y i))
    {r β:Space d}(dr:Tendsto (fun i=>M (φ i) (logvec (y i))) atTop (𝓝 r))
    (di:Tendsto (fun i=>M (φ i) (argvec (y i))) atTop (𝓝 β)):
    ∃c∈C,Nonempty (ChartRun c M r β):=by
  classical
  let ε(i:ℕ):ℝ:=1/((i:ℝ)+1)
  have et:Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have pick:=hy.mono fun i h=>chart_covers_samples C cov h.1 h.2 (ε:=ε i) (by dsimp [ε];positivity)
  obtain ⟨c,cm,fr⟩:=(frequently_exists_finset C).mp pick.frequently
  obtain ⟨σ,sm,ok⟩:=extraction_of_frequently_atTop fr
  choose t tm w live wb wt a ea small using ok
  obtain ⟨v,vm,τ,tn,tv⟩:=(isCompact_closedBall (0:Vec d) c.rad).tendsto_subseq tm
  let ψ:=σ∘τ
  have ψt:Tendsto ψ atTop atTop:=sm.tendsto_atTop.comp tn.tendsto_atTop
  let ι:=φ∘ψ
  have ιt:Tendsto ι atTop atTop:=pt.comp ψt
  have wv:Tendsto (w∘τ) atTop (𝓝 v):=tv.congr_dist (squeeze_zero (fun _=>dist_nonneg) (fun i=>by
    rw [dist_comm];exact (wt (τ i)).le) (et.comp ψt))
  let δ(i:ℕ):=a (τ i)-principalLogs (y (ψ i))
  have d0:Tendsto δ atTop (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) (fun i=>(small (τ i)).le) (et.comp ψt))
  have rz:Tendsto (fun i=>M (ι i) (realVector (δ i))) atTop (𝓝 0):=by
    have z:realVector (0:Vec n)=0:=rfl
    simpa only [z,map_zero,Function.comp_apply] using moving_input (mt.comp ιt) (continuous_realVector.continuousAt.tendsto.comp d0)
  have iz:Tendsto (fun i=>M (ι i) (imagVec (δ i))) atTop (𝓝 0):=by
    have z:imagVec (0:Vec n)=0:=rfl
    simpa only [z,map_zero,Function.comp_apply] using moving_input (mt.comp ιt) (continuous_imagVec.continuousAt.tendsto.comp d0)
  refine ⟨c,cm,⟨⟨ι,ιt,v,vm,w∘τ,wv,fun i=>⟨live _,wb _⟩,a∘τ,fun _=>ea _,?_,?_,?_⟩⟩⟩
  · refine ⟨1+Real.pi,by positivity,fun i=>(pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun j=>?_)⟩
    have error:|(a (τ i) j).im-(y (ψ i) j).arg|≤1:=by
      have b:‖δ i‖≤1:=(small (τ i)).le.trans (by dsimp [ε];apply (div_le_one (by positivity)).mpr;linarith [Nat.cast_nonneg (σ (τ i)) (α:=ℝ)])
      simpa only [δ,Pi.sub_apply,Complex.sub_im,principalLogs,Complex.log_im] using (Complex.abs_im_le_norm (δ i j)).trans ((norm_le_pi_norm _ j).trans b)
    have hj:=Complex.abs_arg_le_pi (y (ψ i) j)
    change |(a (τ i) j).im|≤1+Real.pi
    calc _=|((a (τ i) j).im-(y (ψ i) j).arg)+(y (ψ i) j).arg|:=by ring_nf
         _≤_:= (abs_add_le ..).trans (add_le_add error hj)
  · have eq(i):realVector (a (τ i))=realVector (δ i)+logvec (y (ψ i)):=by
      funext j;change (a (τ i) j).re=((a (τ i) j).re-(Complex.log _).re)+_
      rw [Complex.log_re];simp [logvec]
    simpa only [ι,Function.comp_apply,eq,map_add,zero_add] using rz.add (dr.comp ψt)
  · have eq(i):imagVec (a (τ i))=imagVec (δ i)+argvec (y (ψ i)):=by
      funext j;change (a (τ i) j).im=((a (τ i) j).im-(Complex.log _).im)+_
      rw [Complex.log_im];simp [argvec]
    simpa only [ι,Function.comp_apply,eq,map_add,zero_add] using iz.add (di.comp ψt)
end EAC.ResultI.Phase15
end

