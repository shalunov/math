module
public import OrdinarySharedSlab16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal ComplexConjugate Classical
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {n e d:ℕ}{W:Set (Point n)}{L:Layout W d}
def timeOffset (e:ℕ)(b:ℝ):Vec (e+1):=timePair b 0
theorem time_add (y:Vec (e+1))(b:ℝ):y+timeOffset e b=timePair (y 0+b) (tailVec y):=by
  funext j;refine Fin.cases rfl (fun k=>?_) j;change y k.succ+0=y k.succ;rw [add_zero]
theorem lift_add (g:Vec e→Vec n)(y:Vec (e+1))(b:ℝ):
    liftedSheet g (y+timeOffset e b)=liftedSheet g y+timeOffset n b:=by rw [time_add,time_add];rfl
theorem lift_add_det (g:Vec e→Vec n)(y:Vec (e+1))(P:Vec (n+1)→L[ℂ]Vec (e+1))(b:ℝ):
    detDensity (P ∘ liftedSheet g) (y+timeOffset e b)=detDensity (P∘liftedSheet g) y:=by
  have eq:(fun u=>(P∘liftedSheet g) (u+timeOffset e b))=fun u=>(P∘liftedSheet g) u+P (timeOffset n b):=by funext u;simp [Function.comp_def,lift_add,map_add]
  simp only [detDensity,←fderiv_comp_add_right (𝕜:=ℂ) (f:=P ∘ liftedSheet g) (timeOffset e b),eq,fderiv_add_const]
theorem im_add_offset (x:Vec (e+1))(b:ℝ):imRead (e+1) (x+timeOffset e b)=imRead (e+1) x:=by
  ext j;refine Fin.cases ?_ (fun k=>?_) j
  · change (x 0+(b:ℂ)).im=(x 0).im;simp
  · change (x k.succ+0).im=(x k.succ).im;simp
theorem Catalogue.component_time_shift (C:Catalogue L)(S:Set (Vec n)){π:Vec n→L[ℂ]Vec e}
    (B:TraceBank (cylinder S) (cylinderLinear π))(Q:Occupied C.occ→WeightCone n→L[ℝ]ℝ×ℝ)
    (R:Branch (n+1) n)(P:Occupied C.occ→Vec (n+1)→L[ℂ]Vec (e+1))(ε b:ℝ):
    (C.component B Q (phase R) P ε).map (fun x=>x+timeOffset n b)=C.component B Q (phase R) P ε:=by
  let T:=fun x:Vec (n+1)=>x+timeOffset n b
  let Z:=cylinder S
  let F:=fun i:Occupied C.occ=>C.cylinderDensity i (Q i) (phase R) (P i) ε
  have tm:Measurable T:=(continuous_id.add continuous_const).measurable
  have equiv (i:Occupied C.occ):(B.graphMeasure (F i)).map T=B.graphMeasure (F i):=by
    ext K mk
    rw [Measure.map_apply tm mk,B.graphMeasure_canonical _ (C.cylinderDensity_local i _ _ _ ε) (C.cylinderDensity_meas i _ _ _ ε B) _ (tm mk),B.graphMeasure_canonical _ (C.cylinderDensity_local i _ _ _ ε) (C.cylinderDensity_meas i _ _ _ ε B) _ mk]
    have peq:⇑(cylinderLinear π)=cylProjection π:=funext (cylinderLinear_apply π)
    rw [peq]
    let H:=fun K':Set (Vec (n+1))=>frameTrace Z (cylProjection π) (mask K' (F i))
    have loc(K':Set (Vec (n+1)))(u)(g h:Vec (e+1)→Vec (n+1))(eq:g=ᶠ[𝓝 u]h):
        mask K' (F i) g u=mask K' (F i) h u:=by dsimp only [mask,F];rw [eq.self_of_nhds,C.cylinderDensity_local i _ _ _ ε u g h eq]
    have shift(t:ℂ)(y:Vec e):H K (timePair t y+timeOffset e b)=H (T ⁻¹' K) (timePair t y):=by
      rw [time_add];change frameTrace _ _ _ (timePair (t+b) y)=frameTrace _ _ _ (timePair t y)
      by_cases ne:Nonempty (FiberFrame S π y)
      · let D:=Classical.choice ne
        rw [frameTrace_eq _ (loc K) (D.liftTime (t+b)),frameTrace_eq _ (loc (T ⁻¹' K)) (D.liftTime t)]
        change (∑j:D.J,mask K _ (liftedSheet (D.g j)) (timePair (t+b) y))=∑j:D.J,mask (T ⁻¹' K) _ (liftedSheet (D.g j)) (timePair t y)
        apply Finset.sum_congr rfl;intro j _
        have te:timePair (t+b) y=timePair t y+timeOffset e b:=(time_add (timePair t y) b).symm
        simp only [te,mask,F,Catalogue.cylinderDensity,lift_add_det,lift_add,phase_re,im_add_offset,Set.mem_preimage,T]
      · have nf(t':ℂ):¬Nonempty (FiberFrame Z (cylProjection π) (timePair t' y)):=fun ⟨G⟩=>ne ⟨G.sliceTime⟩
        simp [frameTrace,nf,Z] at *
    change (∫⁻u,H (T ⁻¹' K) u)=∫⁻u,H K u
    calc _=∫⁻u,H K (u+timeOffset e b):=by apply lintegral_congr;intro u;have z:=shift (u 0) (tailVec u); rw [show timePair (u 0) (tailVec u)=u from timePair_tail u] at z; exact z.symm
         _=_:=lintegral_add_right_eq_self (H K) (timeOffset e b)
  unfold Catalogue.component;rw [Measure.map_finset_sum' tm.aemeasurable];exact Finset.sum_congr rfl (fun i _=>equiv i)
end EAC.ResultI.StrictCone.Newton16
end
