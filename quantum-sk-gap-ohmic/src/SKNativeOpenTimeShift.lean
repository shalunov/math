module
public import SKColdPhysicalColdCrop
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

/-- Translation on the *actual* right-continuous telegraph tape. -/
def translateTape (v : ℝ) (y : PathP) : PathP := by
  let g := fun t : ℝ=>t+v
  have hm : Measurable g := measurable_id.add measurable_const
  have hc : Continuous g := continuous_id.add continuous_const
  have hi : Function.Injective g := fun _ _ h=>add_right_cancel h
  refine ⟨bitP y ∘ g,(bitPath y).comp hm,?_,?_⟩
  · apply (y.property.2.1.preimage hi).mono
    intro t ht
    exact fun h=>ht (h.comp hc.continuousAt)
  · intro t
    have hp : ContinuousWithinAt (bitP y) (Ici (g t)) (g t) := y.property.2.2 _
    have hg : ContinuousWithinAt g (Ici t) t := hc.continuousWithinAt
    exact hp.comp hg (fun x hx=>by
      change t+v≤x+v
      change t≤x at hx
      linarith)

theorem translateTape_meas (v : ℝ) : Measurable (translateTape v) := by
  apply Measurable.subtype_mk
  exact measurable_pi_lambda _ (fun t=>bitMeas (t+v))

theorem translateTape_sign (v : ℝ) (y : PathP) (t : ℝ) :
    signP (translateTape v y) t=signP y (t+v) := rfl

theorem rate_translateTape {μ : Measure PathP} {Γ : ℝ} (prior : RateP Γ μ) (v : ℝ) :
    RateP Γ (Measure.map (translateTape v) μ) := by
  have hm := translateTape_meas v
  constructor
  · intro t b
    rw [measureReal_def,Measure.map_apply hm (measurableSet_eq_fun (bitMeas t) measurable_const)]
    exact prior.fair (t+v) b
  · intro n x b t c hx ht
    let w := fun i=>x i+v
    have hw : StrictMono w := fun i j h=>by
      change x i+v<x j+v
      linarith [hx h]
    have htw : w (Fin.last n)<t+v := by
      change x (Fin.last n)+v<t+v
      linarith
    simp only [measureReal_def]
    rw [Measure.map_apply hm ((cylinderMeas x b).inter
        (measurableSet_eq_fun (bitMeas t) measurable_const)),
      Measure.map_apply hm (cylinderMeas x b)]
    change μ.real (cylP w b ∩ {y | bitP y (t+v)=c}) =
      μ.real (cylP w b)*poissonP (Γ*(t-x (Fin.last n))) (b (Fin.last n)) c
    have hd : t+v-w (Fin.last n)=t-x (Fin.last n) := by
      change t+v-(x (Fin.last n)+v)=_
      ring
    rw [prior.inc w b (t+v) c hw htw,hd]

/-- Lebesgue time retained by a finite window not necessarily centered
at the test spin. -/
def patchTime (l r : ℝ) : Measure ℝ := volume.restrict (Icc l r)

instance patchTimeFinite (l r : ℝ) : IsFiniteMeasure (patchTime l r) :=
  isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

theorem patchTime_translate (v l r : ℝ) :
    Measure.map (fun x : ℝ=>x+v) (patchTime l r)=patchTime (l+v) (r+v) := by
  have hm : Measurable (fun x : ℝ=>x+v) := measurable_id.add measurable_const
  ext A hA
  rw [patchTime,Measure.map_apply hm hA,Measure.restrict_apply (hm hA),patchTime,Measure.restrict_apply hA]
  have hset : (fun x : ℝ=>x+v) ⁻¹' A ∩ Icc l r =
      (fun x : ℝ=>x+v) ⁻¹' (A∩Icc (l+v) (r+v)) := by
    ext x
    change (x+v∈A ∧ (l≤x ∧ x≤r)) ↔ (x+v∈A ∧ (l+v≤x+v ∧ x+v≤r+v))
    simp only [add_le_add_iff_right]
  rw [hset,← Measure.map_apply hm (hA.inter measurableSet_Icc),map_add_right_eq_self]

def measuredSampleAction (τ : Measure ℝ) (K : ℝ→ℝ)
    (S : PathP→ℝ→ℝ) (y : PathP) : ℝ :=
  (∫ q : ℝ×ℝ,S y q.1*K (q.1-q.2)*S y q.2 ∂(τ.prod τ))/2

theorem measuredSampleAction_meas {τ : Measure ℝ} [IsFiniteMeasure τ] {K : ℝ→ℝ}
    {S : PathP→ℝ→ℝ} (hK : Measurable K) (hS : Measurable (Function.uncurry S)) :
    Measurable (measuredSampleAction τ K S) :=
  (((sampleCellPair_joint_meas hS hK).stronglyMeasurable.integral_prod_right
     (ν:=τ.prod τ)).measurable).div_const 2

/-- Exact simultaneous shift of the original two-time retarded action,
without changing its coefficient or postulating any circular law. -/
theorem measuredSampleAction_shifted_patch (v T : ℝ) (K : ColdIterBath)
    {S : PathP→ℝ→ℝ} (hS : Measurable (Function.uncurry S)) (y : PathP) :
    measuredSampleAction (patchTime (-T-v) (T-v)) K.val S (translateTape v y) =
      sampleCellAction T K.val (fun y t=>S (translateTape v y) (t-v)) y := by
  let g := fun t : ℝ=>t+v
  have hm : Measurable g := measurable_id.add measurable_const
  let τ := patchTime (-T-v) (T-v)
  let f := fun q : ℝ×ℝ =>
    S (translateTape v y) (q.1-v)*K.val (q.1-q.2)*S (translateTape v y) (q.2-v)
  have hf : Measurable f := by
    have h (x : ℝ×ℝ→ℝ) (hx : Measurable x) :
        Measurable (fun q=>S (translateTape v y) (x q-v)) :=
      hS.comp (measurable_const.prodMk (hx.sub_const _))
    exact (h _ measurable_fst).mul (K.property.1.comp (measurable_fst.sub measurable_snd)) |>.mul
      (h _ measurable_snd)
  have he (q : ℝ×ℝ) :
      S (translateTape v y) q.1*K.val (q.1-q.2)*S (translateTape v y) q.2 =
        f (Prod.map g g q) := by
    dsimp [f,g]
    rw [add_sub_cancel_right,add_sub_cancel_right,add_sub_add_right_eq_sub]
  have hτ : Measure.map g τ=freeTime T := by
    change Measure.map (fun t : ℝ=>t+v) (patchTime (-T-v) (T-v))=freeTime T
    rw [patchTime_translate,sub_add_cancel,sub_add_cancel]
    rfl
  have hp : Measure.map (Prod.map g g) (τ.prod τ)=(freeTime T).prod (freeTime T) := by
    rw [← Measure.map_prod_map τ τ hm hm,hτ]
  unfold measuredSampleAction sampleCellAction
  simp_rw [he]
  change ((∫ q,f (Prod.map g g q) ∂(τ.prod τ))/2)=_
  rw [← integral_map (hm.prodMap hm).aemeasurable hf.aestronglyMeasurable,hp]

end SKCold
end
#print axioms SKCold.rate_translateTape
#print axioms SKCold.patchTime_translate
#print axioms SKCold.measuredSampleAction_shifted_patch
