module
public import StrictShellCanonical16
public import StrictOrdinaryShellEnergy16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff
namespace EAC.ResultI.Weighted15.Shell16
open StrictCone.Newton16
variable {n:ℕ}
/-- From the actual physical packet it remains ONLY to instantiate the
affine contraction laws and compact pushforward masses for its measures.
The particular normalized pencil, its real flat interval, PSD on every
angular Borel set and contradiction of the given positive diagonal are
all obtained here from actual packet fields. -/
theorem reject_ordinary_shell (Q:OrdinaryShellInputs n)
    (motion:∀p:ℕ,∀ε:ℝ,0<ε→∀shift:ℝ,Evidence Q.μ Q.M (spatialRadius (fun _=>1) (p:ℂ) ε 1 1 shift)
       timeReal (logLinear timeIm) 1):False:=by
  obtain ⟨T,tf,ray⟩:=Q.rays
  obtain ⟨p,ε,ep,flat⟩:=physical_flatness (fun _:Fin n=>1) (fun _=>1) 1 1 (by decide) (by decide) (fun _=>rfl)
      Q.μ.support Q.μ.isClosed_support T tf ray
  obtain ⟨shift,up⟩:=ordinary_angular_upper Q (p:ℂ) ep
  let s:=spatialRadius (n:=n) (fun _=>1) (p:ℂ) ε 1 1 shift
  let l:=logLinear (timeIm (n:=n))
  let σ:=angularSix Q.μ Q.M s timeReal l 1
  let h:=motion p ε ep shift
  letI(i:Fin 6):IsFiniteMeasure (σ i):=h.finite i
  have up' (u:Vec (n+1)→ℝ):angleOf Q.μ s timeReal l 1 u (Ioi 0)=0:=
    up (posMeasure Q.μ u) 1 (withDensity_absolutelyContinuous ..) h.my
  have bound:∀i,σ i (Ioi 0)=0:=by
    intro i;fin_cases i <;> apply up'
  obtain ⟨edge,fl⟩:=flat shift
  have curve:σ 4 (Iio edge)=0:=by
    apply flat_angular_null Q.μ (shellLevi Q.M s) 1 edge _ _ (curvature_meas _ Q.meas s).aemeasurable h.my
    apply (withDensity_absolutelyContinuous Q.μ _).ae_le
    filter_upwards [Q.good,Measure.support_mem_ae (μ:=Q.μ)] with x good sup
    exact fl Q.M x sup good
  apply physical_time_nonzero Q
  exact real_time_zero Q.closed Q.loc Q.gram Q.good (fun _:Fin n=>1) (fun _=>1) 1 1 (by decide) (by decide) (fun _=>rfl)
     (p:ℂ) ep shift 1 edge (by norm_num) σ s l rfl rfl h.law bound curve
     (angularSix_psd Q.μ Q.M Q.meas s timeReal l 1 h.mz h.my Q.gram)
     (HermitianPair Q.M l l) rfl (hermitian_meas _ Q.meas l l).aemeasurable (h.mz.prodMk h.my).aemeasurable h.joint
end EAC.ResultI.Weighted15.Shell16
end
