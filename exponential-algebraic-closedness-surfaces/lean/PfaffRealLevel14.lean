module
public import PfaffRankAlgebra14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {N:ℕ}

structure LevelCoordinates (N:ℕ) (f:E→F) (x:E) where
  toChart:E→E
  back:E→E
  forward_smooth:ContDiffAt ℝ N toChart x
  backward_smooth:ContDiffAt ℝ N back (toChart x)
  forward_id:fderiv ℝ toChart x=ContinuousLinearMap.id ℝ E
  backward_id:fderiv ℝ back (toChart x)=ContinuousLinearMap.id ℝ E
  left:∀ᶠ y in 𝓝 x,back (toChart y)=y
  right:∀ᶠ z in 𝓝 (toChart x),toChart (back z)=z
  fibre:∀ᶠ y in 𝓝 x,f y=f x ↔ toChart y-toChart x∈(fderiv ℝ f x).ker

/-- Real constant-rank submersion in all rectangular sizes.  The entire local
level set, including the converse, is carried to an affine translate of its
actual differential kernel by mutually inverse finite-smooth coordinates. -/
theorem real_level_chart {f:E→F} {x:E} (hN:0<N) (hf:ContDiffAt ℝ N f x)
    (rank:∀ᶠ y in 𝓝 x,linearRank (fderiv ℝ f y)≤linearRank (fderiv ℝ f x)) :
    Nonempty (LevelCoordinates N f x) := by
  have hn : (N:WithTop ℕ∞)≠0:=by exact_mod_cast hN.ne'
  let L:=fderiv ℝ f x
  obtain ⟨P,one,two⟩:=generalized_inverse L
  let D:=P.comp L
  let T (y:E):=y+P (f y)-D y
  have st:ContDiffAt ℝ N T x:=(contDiffAt_id.add (P.contDiff.contDiffAt.comp x hf)).sub D.contDiff.contDiffAt
  have dt:HasFDerivAt T (ContinuousLinearMap.id ℝ E) x := by
    have h:=((hasFDerivAt_id x).add (P.hasFDerivAt.comp x (hf.differentiableAt hn).hasFDerivAt)).sub D.hasFDerivAt
    simpa only [T,D,L,Pi.sub_def,Pi.add_def,Function.comp_def,id_eq,add_sub_cancel_right] using h
  obtain ⟨g,sg,left,right⟩:=Uniform.Trace14.inverse_finite hN st (dt.fderiv.symm ▸ Function.injective_id)
  let u:=T x
  have gx:g u=x:=left.self_of_nhds
  have dg:fderiv ℝ g u=ContinuousLinearMap.id ℝ E := by
    have m:=(sg.differentiableAt hn).hasFDerivAt.comp x dt
    simpa only [ContinuousLinearMap.comp_id] using m.unique ((hasFDerivAt_id x).congr_of_eventuallyEq left)
  have pr (y:E):D (T y)=P (f y):=by
    change D (_ + _ - _)=_;rw [map_sub,map_add]
    change P (L y)+P (L (P (f y)))-P (L (P (L y)))=_
    rw [two,two];abel
  have proj:(fun z=>P ((f∘g) z))=ᶠ[𝓝 u] D := by
    filter_upwards [right] with z hz
    exact ((pr (g z)).symm.trans (congrArg D hz))
  have gn:Tendsto g (𝓝 u) (𝓝 x):=gx ▸ sg.continuousAt.tendsto
  have near:∀ᶠ z in 𝓝 u,DifferentiableAt ℝ (f∘g) z ∧ (fderiv ℝ (f∘g) z).ker=L.ker := by
    filter_upwards [proj.eventuallyEq_nhds,sg.eventually (by simp),gn.eventually (hf.eventually (by simp)),gn.eventually rank]
      with z eq hg1 hf1 rk
    have dh:=(hf1.differentiableAt hn).hasFDerivAt.comp z (hg1.differentiableAt hn).hasFDerivAt
    have e : P.comp (fderiv ℝ (f∘g) z)=D := (P.hasFDerivAt.comp z dh.differentiableAt.hasFDerivAt).unique (D.hasFDerivAt.congr_of_eventuallyEq eq)
    have le:linearRank (fderiv ℝ (f∘g) z)≤linearRank (fderiv ℝ f (g z)):=dh.fderiv ▸ linearRank_comp_le _ _
    have dl: D.ker=L.ker:=composite_kernel (le_of_eq (generalized_linearRank one).symm)
    have loss:linearRank (fderiv ℝ (f∘g) z)≤linearRank (P.comp (fderiv ℝ (f∘g) z)):=by rw [e,generalized_linearRank one];exact le.trans rk
    exact ⟨dh.differentiableAt,(composite_kernel loss).symm.trans (e ▸ dl)⟩
  let shift (w:L.ker):=u+(w:E)
  have sh0:shift 0=u:=by simp [shift]
  have shd (w:L.ker): HasFDerivAt shift L.ker.subtypeL w := by
    exact (L.ker.subtypeL.hasFDerivAt.const_add u)
  let H:=f∘g∘shift
  have small:∀ᶠ w:L.ker in 𝓝 0,HasFDerivAt H (0:L.ker→L[ℝ] F) w := by
    filter_upwards [(sh0 ▸ (shd 0).continuousAt.tendsto).eventually near] with w hw
    have dh:=hw.1.hasFDerivAt.comp w (shd w)
    have zero:(fderiv ℝ (f∘g) (shift w)).comp L.ker.subtypeL=0:=by
      ext t;exact (hw.2.symm ▸ t.property : (t:E)∈(fderiv ℝ (f∘g) (shift w)).ker)
    exact zero ▸ dh
  obtain ⟨ε,pe,good⟩:=Metric.mem_nhds_iff.mp small
  have stable (w:L.ker) (hw:‖w‖<ε):H w=H 0 :=
    isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0:L.ker) ε).isPreconnected
      (fun t ht=>(good ht).differentiableAt.differentiableWithinAt) (fun t ht=>(good ht).fderiv) (by simpa using hw) (mem_ball_self pe)
  refine ⟨⟨T,g,st,sg,dt.fderiv,dg,left,right,?_⟩⟩
  filter_upwards [left,st.continuousAt.tendsto.eventually (ball_mem_nhds u pe)] with y hy nearY
  constructor
  · intro eq
    have z:D (T y-T x)=0:=by rw [map_sub,pr,pr,eq,sub_self]
    change L (T y-T x)=0
    rw [←one (T y-T x),show P (L (T y-T x))=0 from z,map_zero]
  intro mem
  let t:L.ker:=⟨T y-u,mem⟩
  have h:=stable t (by change ‖T y-u‖<ε;exact (dist_eq_norm (T y) u) ▸ nearY)
  have e:shift t=T y:=by change u+(T y-u)=T y;abel
  change f (g (shift t))=f (g (shift 0)) at h
  rwa [e,sh0,gx,hy] at h
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
end
