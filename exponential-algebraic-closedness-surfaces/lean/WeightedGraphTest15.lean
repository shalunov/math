module
public import WeightedMixedAction15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n e:ℕ} {S:Set (Vec n)} {π:Vec n→Vec e}

theorem TraceBank.graphMeasure_lintegral (B:TraceBank S π) (L:(Vec e→Vec n)→Vec e→ℝ≥0∞)
    (loc:∀u f g,f=ᶠ[𝓝 u]g→L f u=L g u) (me:∀i j,AEMeasurable (L (B.g i j)) (volume.restrict (B.part i)))
    (f:Vec n→ℝ≥0∞) (fm:Measurable f):
    (∫⁻x,f x ∂B.graphMeasure L)=∫⁻u,frameTrace S π (fun g v=>f (g v)*L g v) u:=by
  have eq (i) (j:B.J i):B.fullMap ⟨i,j⟩=ᵐ[volume.restrict (B.part i)]B.g i j:=by
    filter_upwards [ae_restrict_mem (B.measurable i)] with v hv;simp [TraceBank.fullMap,hv]
  have ms (i) (j:B.J i):AEMeasurable (fun v=>f (B.g i j v)) (volume.restrict (B.part i)):=
    ((fm.comp (B.fullMap_meas ⟨i,j⟩)).aemeasurable).congr (by filter_upwards [eq i j] with v hv;exact congrArg f hv)
  rw [TraceBank.graphMeasure,lintegral_sum_measure,B.trace_lintegral _ (fun v g h gh=>by rw [gh.self_of_nhds,loc v g h gh]) (fun i j=>(ms i j).mul (me i j))]
  apply tsum_congr;intro a
  rw [lintegral_map fm (B.fullMap_meas a)]
  change (∫⁻v,(f∘B.fullMap a) v ∂(volume.restrict (B.part a.1)).withDensity (L (B.g a.1 a.2)))=_
  rw [lintegral_withDensity_eq_lintegral_mul₀ (me a.1 a.2) (fm.comp (B.fullMap_meas a)).aemeasurable]
  apply lintegral_congr_ae;filter_upwards [eq a.1 a.2] with v hv;change _*f (B.fullMap a v)=_;rw [hv,mul_comm]

namespace Fan
open StrictCone (axis)
variable {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
theorem chartMixed_local (A:I→Vec n→L[ℂ]ℂ) (C:J→Vec n→L[ℂ]ℂ) (a b:ℝ) (u:Vec 2) (g h:Vec 2→Vec n) (eq:g=ᶠ[𝓝 u]h):
    chartMixed A C a b g u=chartMixed A C a b h u:=by simp only [chartMixed,eq.self_of_nhds,eq.fderiv_eq]

theorem chartMixed_bank_meas {S:Set (Vec n)} {π:Vec n→Vec 2} (B:TraceBank S π)
    (A:I→Vec n→L[ℂ]ℂ) (C:J→Vec n→L[ℂ]ℂ) {a b:ℝ} (ap:0<a) (bp:0<b) (i) (j:B.J i):
    AEMeasurable (chartMixed A C a b (B.g i j)) (volume.restrict (B.part i)):=by
  let g:=B.g i j
  have cg:ContDiffOn ℂ 1 g (B.Ω i):=B.graphs.1 ⟨i,j⟩
  have fd:ContinuousOn (fun x=>fderiv ℂ g x) (B.Ω i):=cg.continuousOn_fderiv_of_isOpen (B.opn i) le_rfl
  have d (s:Fin 2):ContinuousOn (fun x=>fderiv ℂ g x (axis s)) (B.Ω i):=fd.clm_apply continuousOn_const
  have edgec (L:I→Vec n→L[ℂ]ℂ) (s r:I) (j:Fin 2):ContinuousOn (fun x=>edge L s r (fderiv ℂ g x (axis j))) (B.Ω i):=
    ((L s).continuous.comp_continuousOn (d j)).sub ((L r).continuous.comp_continuousOn (d j))
  have ee (s r:I) (p q:J):ContinuousOn (fun x=>edgeMinor A C s r p q (fderiv ℂ g x (axis 0)) (fderiv ℂ g x (axis 1))) (B.Ω i):=by
    have ce (j:Fin 2):ContinuousOn (fun x=>edge C p q (fderiv ℂ g x (axis j))) (B.Ω i):=((C p).continuous.comp_continuousOn (d j)).sub ((C q).continuous.comp_continuousOn (d j))
    exact ((edgec A s r 0).mul (ce 1)).sub ((edgec A s r 1).mul (ce 0))
  have pA (s r:I):ContinuousOn (fun x=>pairWeight (imaginary A) a (g x) s r) (B.Ω i):=(Complex.continuous_re.comp (pairWeight_smooth A a s r).continuous).comp_continuousOn cg.continuousOn
  have pB (p q:J):ContinuousOn (fun x=>pairWeight (imaginary C) b (g x) p q) (B.Ω i):=(Complex.continuous_re.comp (pairWeight_smooth C b p q).continuous).comp_continuousOn cg.continuousOn
  have cont:ContinuousOn (chartMixed A C a b g) (B.Ω i):=by
    change ContinuousOn (fun x=>ENNReal.ofReal (mixedLevi _ _ (g x) (fderiv ℂ g x (axis 0)) (fderiv ℂ g x (axis 1))).re) _
    simp only [mixed_positive_sum A C ap bp,Complex.ofReal_re]
    apply ENNReal.continuous_ofReal.comp_continuousOn
    exact continuousOn_finsetSum _ fun s _=>continuousOn_finsetSum _ fun r _=>continuousOn_finsetSum _ fun p _=>continuousOn_finsetSum _ fun q _=>
      (((pA s r).mul (pB p q)).mul ((ee s r p q).norm.pow 2))
  exact (cont.mono (B.sub i)).aemeasurable (B.measurable i)
end Fan
end EAC.ResultI.Weighted15
end
