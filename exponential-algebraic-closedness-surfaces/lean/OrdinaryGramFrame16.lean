module
public import OrdinaryLiftedGram16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15
variable {n d:ℕ} {S:Set (Vec n)} {π:Vec n→Vec d}
def weightedFrame {F:Type*}[Semiring F][Algebra ℝ F](S:Set (Vec n))(π:Vec n→Vec d)
    (L:(Vec d→Vec n)→Vec d→ℝ≥0∞)(f:Vec n→F):Vec d→F:=
  frameTrace S π (fun g v=>f (g v)*algebraMap ℝ F (L g v).toReal)
theorem gram_frame_pos (B:TraceBank S π)(L:(Vec d→Vec n)→Vec d→ℝ≥0∞)
    (loc:∀u f g,f=ᶠ[𝓝 u]g→L f u=L g u)
    (me:∀(Z:TraceBank S π) i j,AEMeasurable (L (Z.g i j)) (volume.restrict (Z.part i)))
    (fin:∀g u,L g u≠⊤)(f:Vec n→ℝ)(fc:Continuous f)(fi:Integrable f (B.graphMeasure L))(pos:∀x,0≤f x):
    Integrable (weightedFrame S π L f) volume ∧
    (∫u,weightedFrame S π L f u)=(∫x,f x ∂B.graphMeasure L):=by
  let E:=fun (g:Vec d→Vec n) v=>ENNReal.ofReal (f (g v))*L g v
  have bound g u:E g u≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin g u)
  have ms:AEMeasurable (frameTrace S π E) volume:=by
    apply frameTrace_meas
    · intro u g h gh;dsimp only [E];rw [gh.self_of_nhds,loc _ _ _ gh]
    intro Z i j
    have w:AEMeasurable (Z.g i j) (volume.restrict (Z.part i)):=((Z.graphs.1 (⟨i,j⟩:Z.Index)).continuousOn.mono (Z.sub i)).aemeasurable (Z.measurable i)
    exact ((ENNReal.measurable_ofReal.comp fc.measurable).comp_aemeasurable w).mul (me Z i j)
  have efin u:frameTrace S π E u<⊤:=by
    unfold frameTrace;split
    · exact (ENNReal.sum_ne_top.mpr (fun j _=>bound _ _)).lt_top
    · simp
  have eq:weightedFrame S π L f=fun u=>(frameTrace S π E u).toReal:=by
    funext u;by_cases h:Nonempty (FiberFrame S π u)
    · simp only [weightedFrame,frameTrace,dif_pos h,ENNReal.toReal_sum (fun j _=>bound _ _),E,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pos _),Algebra.algebraMap_self_apply]
    · simp [weightedFrame,frameTrace,h]
  have lin:=B.graphMeasure_lintegral L loc (me B) _ (ENNReal.measurable_ofReal.comp fc.measurable)
  have value:(∫⁻u,frameTrace S π E u)=ENNReal.ofReal (∫x,f x ∂B.graphMeasure L):=by
    rw [ofReal_integral_eq_lintegral_ofReal fi (ae_of_all _ pos)];exact lin.symm
  rw [eq];refine ⟨integrable_toReal_of_lintegral_ne_top ms (value.trans_ne ENNReal.ofReal_ne_top),?_⟩
  rw [integral_toReal ms (ae_of_all _ efin),value,ENNReal.toReal_ofReal (integral_nonneg pos)]
theorem gram_frame_real (B:TraceBank S π)(L:(Vec d→Vec n)→Vec d→ℝ≥0∞)
    (loc:∀u f g,f=ᶠ[𝓝 u]g→L f u=L g u)
    (me:∀(Z:TraceBank S π) i j,AEMeasurable (L (Z.g i j)) (volume.restrict (Z.part i)))
    (fin:∀g u,L g u≠⊤)(f:Vec n→ℝ)(fc:Continuous f)(fi:Integrable f (B.graphMeasure L)):
    Integrable (weightedFrame S π L f) volume ∧
    (∫u,weightedFrame S π L f u)=(∫x,f x ∂B.graphMeasure L):=by
  let P:=fun x=>max (f x) 0
  let N:=fun x=>max (-f x) 0
  have hp:=gram_frame_pos B L loc me fin P (fc.max continuous_const) fi.pos_part (fun _=>le_max_right ..)
  have hn:=gram_frame_pos B L loc me fin N (fc.neg.max continuous_const) fi.neg_part (fun _=>le_max_right ..)
  have pn x:P x-N x=f x:=by
    dsimp only [P,N];rcases le_total 0 (f x) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos_of_nonneg h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg_of_nonpos h),zero_sub,neg_neg]
  have eq:weightedFrame S π L f=fun u=>weightedFrame S π L P u-weightedFrame S π L N u:=by
    funext u;by_cases h:Nonempty (FiberFrame S π u)
    · simp only [weightedFrame,frameTrace,dif_pos h,←Finset.sum_sub_distrib,←sub_mul,pn]
    · simp [weightedFrame,frameTrace,h]
  rw [eq];refine ⟨hp.1.sub hn.1,?_⟩
  rw [integral_sub hp.1 hn.1,hp.2,hn.2,←integral_sub (f:=P) (g:=N) fi.pos_part fi.neg_part]
  exact integral_congr_ae (ae_of_all _ pn)
end EAC.ResultI.StrictCone.Newton16
end
