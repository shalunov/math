module
public import StrictTraceStokes16
public import Mathlib.MeasureTheory.Integral.Layercake
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Trace16
variable {d:ℕ} {I:Type} [Fintype I]
/-- An upper area inequality for a finite overlapping family of possibly
ramified and noninjective charts. Different target heights can be realized
on different sheets. No Borel selection of a preimage or a sheet enumeration
is assumed. The only witnesses are pointwise, almost everywhere. -/
theorem upper_area (S:I→Set (Vec d)) (ms:∀i,MeasurableSet (S i)) (π:I→Vec d→Vec d)
    (df:∀i x,x∈S i→DifferentiableAt ℂ (π i) x)
    (F:Vec d→ℝ) (nf:0≤ᵐ[volume] F) (mf:AEMeasurable F volume)
    (G:I→Vec d→ℝ) (ng:∀i x,0≤G i x) (mg:∀i,Measurable (G i))
    (cover:∀ᵐ y:Vec d,0<F y→∃i x,x∈S i ∧ π i x=y ∧ F y≤G i x):
    ∫⁻y,ENNReal.ofReal (F y) ≤ ∑i,∫⁻x in S i,ENNReal.ofReal (‖(fderiv ℂ (π i) x).det‖^2 * G i x):=by
  classical
  let J (i:I) (x:Vec d):=ENNReal.ofReal (‖(fderiv ℂ (π i) x).det‖^2)
  let M (i:I):=(volume.restrict (S i)).withDensity (J i)
  let U (i:I) (r:ℝ):={x:Vec d|r<G i x}
  have measU (i) (r):MeasurableSet (U i r):=measurableSet_lt measurable_const (mg i)
  have area (i:I) (r:ℝ):volume (π i '' (U i r ∩ S i))≤M i (U i r):=by
    rw [show M i (U i r)=_ from withDensity_apply _ (measU i r),Measure.restrict_restrict (measU i r)]
    have hd (x) (hx:x∈U i r ∩ S i):HasFDerivWithinAt (π i) ((fderiv ℂ (π i) x).restrictScalars ℝ) (U i r ∩ S i) x:=
      ((df i x hx.2).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    simpa only [normSq_real_det,J] using addHaar_image_le_lintegral_abs_det_fderiv volume ((measU i r).inter (ms i)) hd
  have levels (r:ℝ) (rp:0<r):volume {y|r<F y} ≤ ∑i,M i (U i r):=by
    calc
      _ ≤ volume (⋃i,π i '' (U i r ∩ S i)):=by
        apply measure_mono_ae
        filter_upwards [cover] with y cy
        intro hy
        obtain ⟨i,x,hx,ey,b⟩:=cy (rp.trans hy)
        exact mem_iUnion.mpr ⟨i,x,⟨hy.trans_le b,hx⟩,ey⟩
      _ ≤ ∑i,volume (π i '' (U i r ∩ S i)):=measure_iUnion_fintype_le .. 
      _ ≤ _:=Finset.sum_le_sum (fun i _=>area i r)
  have ant (i:I):Antitone (fun r=>M i (U i r)):=fun _ _ h=>measure_mono (fun _ hr=>h.trans_lt hr)
  rw [lintegral_eq_lintegral_meas_lt volume nf mf]
  calc
    _ ≤ ∫⁻r in Ioi (0:ℝ),∑i,M i (U i r):=setLIntegral_mono' measurableSet_Ioi levels
    _=∑i,∫⁻r in Ioi (0:ℝ),M i (U i r):=lintegral_finsetSum _ (fun i _=>(ant i).measurable)
    _ = _:=by
      apply Finset.sum_congr rfl;intro i _
      have root:=lintegral_eq_lintegral_meas_lt (M i) (Eventually.of_forall (ng i)) (mg i).aemeasurable
      rw [←root]
      have jm:AEMeasurable (J i) (volume.restrict (S i)):=by
        have hj:=aemeasurable_ofReal_abs_det_fderivWithin volume (ms i)
          (fun x hx=>((df i x hx).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt (s:=S i))
        simpa only [normSq_real_det,J] using hj
      change ∫⁻x,ENNReal.ofReal (G i x) ∂((volume.restrict (S i)).withDensity (J i))=_
      rw [lintegral_withDensity_eq_lintegral_mul₀ jm (show AEMeasurable (fun x=>ENNReal.ofReal (G i x)) (volume.restrict (S i)) from (ENNReal.measurable_ofReal.comp (mg i)).aemeasurable)]
      apply lintegral_congr
      intro x;change ENNReal.ofReal _ * ENNReal.ofReal _=_
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
end EAC.ResultI.StrictCone.Trace16
end
