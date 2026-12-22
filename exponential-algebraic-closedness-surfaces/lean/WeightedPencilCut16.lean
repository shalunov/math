module
public import WeightedPencilGateCost16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open DepthCut
theorem curvature_meas (e:Frame){U:Set Plane}(op:IsOpen U)(B:PencilBank e U){χ:Plane→ℝ}(cm:Measurable χ)
    (g:Plane→ℂ)(ag:∀p,AnalyticAt ℂ g p){c:ℝ}(cp:0<c)(d:ℝ)(sq:Bool):
    Measurable (fun z=>curvature (B z) χ (DepthCut.potential g c d sq)):=by
  have sm:ContDiff ℝ 2 (logRamp c d ∘g):=contDiff_iff_contDiffAt.mpr (fun p=>((smooth_logRamp cp d).of_le (by decide)).contDiffAt.comp p (((ag p).contDiffAt (n:=2)).restrict_scalars ℝ))
  have sp:ContDiff ℝ 2 (DepthCut.potential g c d sq):=by cases sq <;> first |exact sm|exact sm.pow 2
  let L:=fun q v=>χ q*curveLevi (DepthCut.potential g c d sq) q v
  exact (integrated_density e op B L (mul_weight (levi_weight _) _) (cm.mul ((levi_meas sp).comp (measurable_id.prodMk measurable_const)))).1
theorem pencil_cut_price {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p):
    ∃k:ℝ,0≤k ∧∀(e:Frame){U T:Set Plane},IsOpen U→MeasurableSet T→tsupport χ⊆U→tsupport χ⊆T→
    ∀(B:PencilBank e U)(g:Plane→ℂ),(∀p,AnalyticAt ℂ g p)→∀(ψ:Plane→ℝ),ContDiff ℝ 2 ψ→HasCompactSupport ψ→
    tsupport ψ⊆U→(∀p,0≤ψ p)→(∀p∈tsupport χ,ψ p=1)→∀c>0,∀η>0,
    let C:=fun f d sq=>∫⁻z,curvature (B z) f (DepthCut.potential g c d sq)
    (∫⁻z,∫⁻x,ENNReal.ofReal |curveLevi (badCut χ c g) ((B z).point x) ((B z).vel x)| ∂(B z).paramVolume)≤
    ENNReal.ofReal k * totArea e B (T∩depthRegion U g (Real.exp (-2/c)))+ENNReal.ofReal η*totArea e B T+
      (C χ 4 false+C χ 3 false)+ENNReal.ofReal (2*k^2/η)*(C ψ 4 true+C ψ 3 true):=by
  obtain ⟨k,kp,es⟩:=bad_cut_mass sc hc nn
  refine ⟨k,kp,?_⟩;intro e U T op tm su st B g ag ψ ps pc pu pn one c cp η ep C
  let price:=ENNReal.ofReal (2*k^2/η)
  let E:=T∩depthRegion U g (Real.exp (-2/c))
  have em:MeasurableSet E:=tm.inter (depthRegion_meas op (fun p _=>(ag p).continuousAt.continuousWithinAt) _)
  let f:=fun (j:ℝ) (z:ℂ)=>curvature (B z) χ (DepthCut.potential g c j false)
  let h:=fun (j:ℝ) (z:ℂ)=>curvature (B z) ψ (DepthCut.potential g c j true)
  have fm j:Measurable (f j):=curvature_meas e op B sc.continuous.measurable g ag cp j false
  have hm j:Measurable (h j):=curvature_meas e op B ps.continuous.measurable g ag cp j true
  let a:=fun z=>ENNReal.ofReal k*(B z).area E;let b:=fun z=>ENNReal.ofReal η*(B z).area T
  have am:Measurable a:=measurable_const.mul (integrated_area e op em B).1
  have bm:Measurable b:=measurable_const.mul (integrated_area e op tm B).1
  have upper:(∫⁻z,∫⁻x,ENNReal.ofReal |curveLevi (badCut χ c g) ((B z).point x) ((B z).vel x)| ∂(B z).paramVolume)≤
       ∫⁻z,(a z+b z)+(f 4 z+f 3 z)+price*(h 4 z+h 3 z):=by
    apply lintegral_mono;intro z
    have eq:=es op (fun p _=>analytic e z p) (fun p _=>ag p) (fun p _ _=>aff_non e z p) su tm st (B z) ψ pn one c cp η ep
    have left:=gate_toll op (fun p _=>analytic e z p) (fun p _=>ag p) (fun p _ _=>aff_non e z p) (B z) sc hc su nn cp
    have right:=gate_toll op (fun p _=>analytic e z p) (fun p _=>ag p) (fun p _ _=>aff_non e z p) (B z) ps pc pu pn cp
    exact eq.trans (add_le_add (add_le_add le_rfl left.1) (mul_le_mul_right right.2 price))
  refine upper.trans_eq ?_
  have ab:Measurable (fun z=>a z+b z):=am.add bm
  have ff:Measurable (fun z=>f 4 z+f 3 z):=(fm 4).add (fm 3)
  rw [lintegral_add_left (f:=fun z=>(a z+b z)+(f 4 z+f 3 z)) (ab.add ff),lintegral_add_left ab,lintegral_add_left am,
    lintegral_add_left (fm 4),lintegral_const_mul' _ _ (show price≠⊤ from ENNReal.ofReal_ne_top),lintegral_add_left (hm 4)]
  dsimp only [a,b]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top];rfl
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
