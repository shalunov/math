module
public import WeightedMaskedAreaRead16
public import WeightedClopenMask16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
theorem compact_roots {F:Plane→ℂ}{K:Set Plane}(kc:IsCompact K)(ct:ContinuousOn F K):
    IsCompact (K∩F ⁻¹' {0}):=by
  letI : CompactSpace K:=isCompact_iff_compactSpace.mp kc
  have c:Continuous (fun x:K=>F x.val):=continuousOn_iff_continuous_restrict.mp ct
  have cl:IsClosed {x:K|F x.val=0}:=isClosed_eq c continuous_const
  have im:=cl.isCompact.image (continuous_subtype_val:Continuous (fun x:K=>x.val))
  convert im using 1;ext q;constructor
  · intro h;exact ⟨⟨q,h.1⟩,h.2,rfl⟩
  · rintro ⟨x,hx,rfl⟩;exact ⟨x.property,hx⟩
theorem masked_area_lower:
    ∃K:ℝ≥0∞,K≠⊤ ∧ ∀{F:PhysPlane→ℂ}{U:Set PhysPlane},IsOpen U→AnalyticOnNhd ℂ F U→
      (∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)→∀B:PatchBank F (regularCurve F U),∀{p:PhysPlane}{r:ℝ},0<r→
      closedBall p r ⊆ U→F p=0→∀{L:Set Plane},MeasurableSet L→p∈L→
      (∀q∈closedBall p r,F q=0→∀ᶠz in 𝓝 q,z∈closedBall p r→F z=0→(z∈L↔q∈L))→
      ENNReal.ofReal (r^2)*(ENNReal.ofReal (2*Real.pi)*volume (ball (0:ℂ) 1))≤K*B.area (closedBall p r∩L):=by
  obtain ⟨K,fin,est⟩:=integrated_probe;refine ⟨K,fin,?_⟩;intro F U op an active B p r rp ins zero L lm pl localClass
  have cp:p∈closedBall p r:=mem_closedBall_self rp.le
  obtain ⟨A⟩:=full_point_normalization (an p (ins cp)) zero (active p (ins cp) zero)
  let X:=closedBall p r∩F ⁻¹' {0}
  obtain ⟨h,smooth,nn,values⟩:=compact_color (L:=L) (compact_roots (isCompact_closedBall p r) (an.continuousOn.mono ins)) (by
    intro q qm;filter_upwards [localClass q qm.1 qm.2] with y local_;intro ym;exact local_ ym.1 ym.2)
  let χ:=probe p r*h
  have support:tsupport χ⊆closedBall p r:=tsupport_mul_subset_left.trans (probe_ts rp)
  have cen:χ p=1:=by change probe p r p*h p=1;rw [probe_center,(values p ⟨cp,zero⟩).eq_of_nhds,if_pos pl,one_mul]
  have trueD(q)(root:F q=0):fderiv ℝ χ q=if q∈L then fderiv ℝ (probe p r) q else 0:=by
    by_cases inside:q∈closedBall p r
    · have ev:=values q ⟨inside,root⟩
      by_cases l:q∈L
      · rw [if_pos l];apply Filter.EventuallyEq.fderiv_eq
        filter_upwards [ev] with y yh;dsimp [χ];rw [yh,if_pos l,mul_one]
      · rw [if_neg l,←fderiv_const_apply (c:=(0:ℝ)) (x:=q) (𝕜:=ℝ)];apply Filter.EventuallyEq.fderiv_eq
        filter_upwards [ev] with y yh;dsimp [χ];rw [yh,if_neg l,mul_zero]
    · have n:q∉tsupport χ:=fun m=>inside (support m)
      have v:q∉tsupport (probe p r):=fun m=>inside (probe_ts rp m)
      simp [fderiv_of_notMem_tsupport ℝ n,fderiv_of_notMem_tsupport ℝ v]
  have cost:=full_center_cost A B op an active ((probe_smooth p r).mul smooth)
    ((isCompact_closedBall p r).of_isClosed_subset isClosed_closure support)
    (fun x=>mul_nonneg (probe_nn p x r) (nn x)) (support.trans ins) cen
  let T(i:ℕ):Set ℂ:=B.piece i∩(B.C i).φ ⁻¹' L
  have tm(i:ℕ):MeasurableSet (T i):=meas_part (B.pm i) ((B.C i).φa.continuousOn.mono inter_subset_left) lm
  let J(i:ℕ)(l:ℂ):ℝ≥0∞:=∫⁻z in T i,projectedFlux p (probe p r) (B.C i).φ l z
  have ja(i:ℕ):AnalyticOnNhd ℂ (B.C i).φ (T i):=(B.C i).φa.mono (inter_subset_left.trans inter_subset_left)
  have jm(i):Measurable (J i):=projected_meas p (probe_smooth p r) (tm i) (ja i)
  have lb:ENNReal.ofReal (2*Real.pi)*volume (ball (0:ℂ) 1)≤∫⁻l in ball (0:ℂ) 1,∑'i,J i l:=by
    rw [←Measure.restrict_apply_univ (μ:=volume),←lintegral_const]
    apply lintegral_mono_ae;filter_upwards [ae_restrict_of_ae cost] with l c using c.trans_eq (B.masked_read p r l lm χ trueD)
  apply (mul_le_mul_right lb (ENNReal.ofReal (r^2))).trans
  rw [lintegral_tsum (fun i=>(jm i).aemeasurable),B.masked_area p r lm,←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun i=>est p rp (tm i) (ja i))
end EAC.ResultI.Weighted15.Divisor16
end
