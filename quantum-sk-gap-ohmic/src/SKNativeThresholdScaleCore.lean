module
public import SKNativeThresholdRate
public import SKNativeThresholdCap

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Current
open scoped ENNReal Classical
namespace SKCold

def DilateTape {a : ℝ} (ha : 0<a) (y : PathP) : PathP := by
  let g := fun t : ℝ=>a*t
  have hm : Measurable g := measurable_const.mul measurable_id
  have hc : Continuous g := continuous_const.mul continuous_id
  have hinj : Function.Injective g := fun _ _ h=>mul_left_cancel₀ ha.ne' h
  refine ⟨bitP y ∘ g,(bitPath y).comp hm, ?_,?_⟩
  · apply (y.property.2.1.preimage hinj).mono
    intro t ht
    exact fun h=>ht (h.comp hc.continuousAt)
  · intro t
    exact (y.property.2.2 (a*t)).comp hc.continuousWithinAt
      (fun x hx=>mul_le_mul_of_nonneg_left hx ha.le)

theorem DilateTape_meas {a : ℝ} (ha : 0<a) : Measurable (DilateTape ha) := by
  apply Measurable.subtype_mk
  exact measurable_pi_lambda _ (fun t=>bitMeas (a*t))

theorem rate_map_dilateTape {μ : Measure PathP} {a r : ℝ} (ha : 0<a)
    (prior : RateP r μ) :
    RateP (a*r) (Measure.map (DilateTape ha) μ) := by
  have hm := DilateTape_meas ha
  constructor
  · intro t b
    rw [measureReal_def,Measure.map_apply hm (measurableSet_eq_fun (bitMeas t) measurable_const)]
    exact prior.fair (a*t) b
  · intro n x b t c hx ht
    let q := fun i=>a*x i
    have hq : StrictMono q := fun _ _ h=>mul_lt_mul_of_pos_left (hx h) ha
    have htq : q (Fin.last n)<a*t := mul_lt_mul_of_pos_left ht ha
    simp only [measureReal_def]
    rw [Measure.map_apply hm ((cylinderMeas x b).inter
        (measurableSet_eq_fun (bitMeas t) measurable_const)),
      Measure.map_apply hm (cylinderMeas x b)]
    change μ.real (cylP q b ∩ {y | bitP y (a*t)=c}) =
      μ.real (cylP q b) * poissonP (a*r*(t-x (Fin.last n))) (b (Fin.last n)) c
    have he : r*(a*t-q (Fin.last n))=a*r*(t-x (Fin.last n)) := by
      change r*(a*t-a*x (Fin.last n))=a*r*(t-x (Fin.last n))
      ring
    rw [prior.inc q b (a*t) c hq htq,he]

theorem freeTime_map_scale {a : ℝ} (ha : 0<a) (T : ℝ) :
    Measure.map (fun t : ℝ=>a*t) (freeTime T)=ENNReal.ofReal a⁻¹ • freeTime (a*T) := by
  have hm : Measurable (fun t : ℝ=>a*t) := measurable_const.mul measurable_id
  ext s hs
  rw [freeTime,Measure.map_apply hm hs,Measure.restrict_apply (hm hs),Measure.smul_apply,
    freeTime,Measure.restrict_apply hs]
  have hSet : (fun t : ℝ=>a*t) ⁻¹' s ∩ Icc (-T) T =
      (fun t : ℝ=>a*t) ⁻¹' (s∩Icc (-(a*T)) (a*T)) := by
    ext x
    change (a*x∈s ∧ (-T≤x ∧ x≤T)) ↔ (a*x∈s ∧ (-(a*T)≤a*x ∧ a*x≤a*T))
    rw [← mul_neg, mul_le_mul_iff_right₀ ha, mul_le_mul_iff_right₀ ha]
  rw [hSet,←Measure.map_apply hm (hs.inter measurableSet_Icc),Real.map_volume_mul_left ha.ne',
    abs_of_pos (inv_pos.mpr ha),Measure.smul_apply]

def colderScale (b : ℝ) (hb : b∈Icc (0:ℝ) 1) (C : ColdIterBath) : ColdIterBath :=
  ⟨fun t=>b*C.val t,measurable_const.mul C.property.1,
    fun t=>by
      rw [abs_mul,abs_of_nonneg hb.1]
      exact (mul_le_mul_of_nonneg_left (C.property.2 t) hb.1).trans (by simpa using hb.2)⟩

theorem freeAction_exact_scale {a : ℝ} (ha : 0<a) (hA : 1≤a)
    (T : ℝ) (K : ColdIterBath) (y : PathP) :
    let b := a⁻¹*a⁻¹
    let hb : b∈Icc (0:ℝ) 1 := ⟨by positivity,
      mul_le_one₀ (inv_le_one_of_one_le₀ hA) (inv_nonneg.mpr ha.le) (inv_le_one_of_one_le₀ hA)⟩
    freeAction T (coldDilate a K).val (DilateTape ha y)=freeAction (a*T) (colderScale b hb K).val y := by
  intro b hb
  let g : ℝ→ℝ := fun t=>a*t
  have hm : Measurable g := measurable_const.mul measurable_id
  have hPair (p : ℝ×ℝ) :
      freePair (coldDilate a K).val (DilateTape ha y) p =
        freePair K.val y (Prod.map g g p) := by
    unfold freePair internalP signP bitP
    simp only [coldDilate,DilateTape,Function.comp_apply,Prod.map_fst,Prod.map_snd]
    congr 2; dsimp [g]; ring
  have hf : Measurable (freePair K.val y) :=
    (freePair_meas K.property.1).comp (measurable_const.prodMk measurable_id)
  have hMap : Measure.map (Prod.map g g) ((freeTime T).prod (freeTime T)) =
      ENNReal.ofReal b • (freeTime (a*T)).prod (freeTime (a*T)) := by
    rw [←Measure.map_prod_map _ _ hm hm,freeTime_map_scale ha T,
      Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
  unfold freeAction
  simp_rw [hPair]
  rw [← integral_map (hm.prodMap hm).aemeasurable hf.aestronglyMeasurable,hMap,
    integral_smul_measure,ENNReal.toReal_ofReal hb.1,smul_eq_mul]
  have hsc (q : ℝ×ℝ) : freePair (colderScale b hb K).val y q=b*freePair K.val y q := by
    simp only [freePair,internalP,colderScale]
    ring
  simp_rw [hsc,integral_const_mul]

end SKCold
end
#print axioms SKCold.rate_map_dilateTape
#print axioms SKCold.freeTime_map_scale
#print axioms SKCold.freeAction_exact_scale
