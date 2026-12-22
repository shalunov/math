module
public import WeightedPolynomialNull15
public import WeightedStripBox15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace EAC.ResultI.Weighted15

def thinCoord (a:ℝ) (z:ℂ):ℂ:=⟨z.re,a*z.im⟩
def thin {e:ℕ} (K:Finset (Fin e)) (ε:ℝ) (x:Vec e):Vec e:=fun i=>thinCoord (if i∈K then ε else 1) (x i)

theorem continuous_thinCoord:Continuous (fun (u : ℝ × ℂ) => thinCoord u.1 u.2):=by
  change Continuous (fun (u : ℝ × ℂ) => Complex.mk u.2.re (u.1*u.2.im))

  exact (Complex.equivRealProdCLM.symm.continuous.comp ((Complex.continuous_re.comp continuous_snd).prodMk (continuous_fst.mul (Complex.continuous_im.comp continuous_snd))))

theorem continuous_thin {e:ℕ} (K:Finset (Fin e)):Continuous (fun (u : ℝ × Vec e) => thin K u.1 u.2):=by
  apply continuous_pi;intro i;unfold thin;split <;> exact continuous_thinCoord.comp (Continuous.prodMk (by fun_prop) ((continuous_apply i).comp continuous_snd))

theorem thinCoord_measure {a:ℝ} (ha:0<a):
    (volume:Measure ℂ).map (thinCoord a)=ENNReal.ofReal a⁻¹ • volume:=by
  let E:=Complex.measurableEquivRealProd
  have h:(volume:Measure ℂ)=((volume:Measure ℝ).prod volume).map E.symm:=Complex.volume_preserving_equiv_real_prod.symm.map_eq.symm
  let f:ℝ×ℝ→ℝ×ℝ:=Prod.map id (a*·)
  have ids:(thinCoord a) ∘ E.symm=E.symm ∘ f:=by rfl
  have hme:Measurable (thinCoord a):=(continuous_thinCoord.comp (continuous_const.prodMk continuous_id)).measurable
  have fm:Measurable f:=measurable_id.prodMap (measurable_const_mul a)
  conv_lhs=>rw [h,Measure.map_map hme E.symm.measurable,ids,←Measure.map_map E.symm.measurable fm]
  rw [←Measure.map_prod_map _ _ measurable_id (measurable_const_mul a),Measure.map_id,Real.map_volume_mul_left ha.ne',abs_of_pos (inv_pos.mpr ha),Measure.prod_smul_right,Measure.map_smul _ E.symm.measurable.aemeasurable,←h]

theorem thin_measure {e:ℕ} (K:Finset (Fin e)) {ε:ℝ} (ep:0<ε):
    (volume:Measure (Vec e)).map (thin K ε)=(ENNReal.ofReal ε⁻¹)^K.card • volume:=by
  classical
  let a:Fin e→ℝ:=fun i=>if i∈K then ε else 1
  let c:Fin e→ℝ≥0∞:=fun i=>ENNReal.ofReal (a i)⁻¹
  have ap (i:Fin e):0<a i:=by dsimp [a];split <;> positivity
  haveI (i:Fin e):SigmaFinite (c i • (volume:Measure ℂ)):=by
    rw [←ENNReal.coe_toNNReal (a:=c i) ENNReal.ofReal_ne_top]
    change SigmaFinite ((c i).toNNReal • (volume:Measure ℂ))
    infer_instance
  have hyp (i:Fin e):MeasurePreserving (thinCoord (a i)) volume (c i • volume):=
    ⟨(continuous_thinCoord.comp (continuous_const.prodMk continuous_id)).measurable,thinCoord_measure (ap i)⟩
  have mp: (volume:Measure (Vec e)).map (thin K ε)=Measure.pi (fun i=>c i • (volume:Measure ℂ)):=(measurePreserving_pi _ _ hyp).map_eq
  rw [mp]
  have cv:(∏i,c i)=(ENNReal.ofReal ε⁻¹)^K.card:=by
    simp [c,a,apply_ite,Finset.prod_ite_mem]
  rw [←cv]
  apply Measure.pi_eq
  intro t ht
  simp [Measure.smul_apply,volume_pi_pi,Measure.smul_apply,Finset.prod_mul_distrib]

end EAC.ResultI.Weighted15
end
