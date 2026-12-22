module
public import WeightedProjectedFirstControl16
public import WeightedPriorShadow16
public import ECCountNestedTest16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
theorem unscale_mass {X:ℝ≥0∞}{D u:ℝ}(dp:0<D)(up:0≤u)
    (bd:ENNReal.ofReal (2*Real.pi/D)*X≤ENNReal.ofReal u):X≤ENNReal.ofReal (u*D/(2*Real.pi)):=by
  have wp:0≤D/(2*Real.pi):=by positivity
  have eq:D/(2*Real.pi)*(2*Real.pi/D)=1:=by field_simp [Real.pi_ne_zero]
  calc X=ENNReal.ofReal (D/(2*Real.pi))*(ENNReal.ofReal (2*Real.pi/D)*X):=by rw [←mul_assoc,←ENNReal.ofReal_mul wp,eq,ENNReal.ofReal_one,one_mul]
       _≤_ := (mul_le_mul_right bd _).trans_eq (by rw [←ENNReal.ofReal_mul wp];congr 1;ring)
theorem pencil_price (e:Frame){U T:Set Plane}(op:IsOpen U)(ct:IsCompact T)(B:PencilBank e U)
    {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p)(su:tsupport χ⊆U)(st:tsupport χ⊆T):
    ∃J>0,∀{ι:Type}{l:Filter ι}(F:ι→Plane→ℂ)(D:ι→ℝ)(H:ι→Plane→ℝ){b:ℝ},0<b→
    (∀ᶠt in l,0<D t∧AnalyticOnNhd ℂ (F t) U∧∀p∈U∩T,|H t p|≤b)→
    (∀u>0,∀ᶠt in l,(∫⁻z,ENNReal.ofReal |error e B (F t) χ (H t) (D t) z|)≤ENNReal.ofReal u)→
    ∀ᶠt in l,(∫⁻z,fullTestedMass (equation e z) (F t) (fun p=>ENNReal.ofReal (χ p)))≤ENNReal.ofReal (J*b*D t):=by
  obtain ⟨k,kp,bd⟩:=spatial_levi_bound sc hc
  let v:=e (0,1)
  let K:=k*‖v‖^2
  have kp':0≤K:=by dsimp [K];positivity
  let L:SurfaceDensity:=fun p w=>|curveLevi χ p w|
  have eq:= (integrated_density e op B L (abs_weight (levi_weight χ)) (continuous_abs.measurable.comp ((levi_meas sc).comp (measurable_id.prodMk measurable_const)))).2
  let Z:=ENNReal.ofReal (frameJac e)*(ENNReal.ofReal K*volume T)
  have fin:Z≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ct.measure_lt_top.ne)
  have bound:(∫⁻z,∫⁻x,ENNReal.ofReal |curveLevi χ ((B z).point x) ((B z).vel x)| ∂(B z).paramVolume)≤Z:=by
    refine eq.le.trans (mul_le_mul_right ?_ _)
    calc _ ≤ ∫⁻x in U,T.indicator (fun _=>ENNReal.ofReal K) x:=by
             apply lintegral_mono;intro x
             by_cases hit:x∈T
             · rw [indicator_of_mem hit];exact ENNReal.ofReal_le_ofReal (bd x v)
             · rw [indicator_of_notMem hit];simp only [L,levi_off (fun hx=>hit (st hx)),abs_zero,ENNReal.ofReal_zero,le_rfl]
         _≤∫⁻x,T.indicator (fun _=>ENNReal.ofReal K) x:=setLIntegral_le_lintegral _ _
         _=_:=by rw [lintegral_indicator ct.isClosed.measurableSet,setLIntegral_const]
  refine ⟨(1+Z.toReal)/(2*Real.pi),by positivity,?_⟩
  intro ι l F D H b bp late paid
  filter_upwards [late,paid b bp] with t h err
  have w:=mass_ceiling e op B h.2.1 sc hc nn su st (H t) bp.le h.2.2 h.1
  have upper : ENNReal.ofReal (2*Real.pi/D t)*_≤ENNReal.ofReal (b+b*Z.toReal) := w.trans ((add_le_add err (mul_le_mul_right bound _)).trans_eq (by
    rw [←ENNReal.ofReal_toReal fin,←ENNReal.ofReal_mul bp.le,←ENNReal.ofReal_add bp.le (mul_nonneg bp.le ENNReal.toReal_nonneg),ENNReal.toReal_ofReal ENNReal.toReal_nonneg]))
  exact (unscale_mass h.1 (by positivity) upper).trans_eq (by congr 1;ring)
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
