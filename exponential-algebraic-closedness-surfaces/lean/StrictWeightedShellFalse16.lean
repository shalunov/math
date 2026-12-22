module
public import StrictWeightedFaithful16
public import StrictOrdinaryShellEnergy16
public import WeightedPhysicalEvidence16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace EAC.ResultI.Weighted15.Shell16
variable {n m:ℕ}
def fixedRadius (w e:Fin n→ℕ)(a L:ℕ)(ap:0<a)(lp:0<L)(deg:∀j,w j*e j=L)(p:ℕ){ε:ℝ}(ep:0<ε)(shift:ℝ):RadiusLaw n:=
  ⟨w,e,a,L,ap,lp,deg,(p:ℂ),ε,ep,shift⟩
theorem weighted_shell_false (μ:Measure (Vec (n+1)))[IsFiniteMeasure μ](M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)(D:Fin (n+1)→Vec (n+1)→ℝ)
    (mm:∀i j,Measurable (M i j))(me:∀i,AEMeasurable (D i) μ)(nn:∀i x,0≤D i x)
    (li:∀i j,LocallyIntegrable (M i j) μ)(ps:∀ᵐx ∂μ,∀u,PositiveValue (rowForm (fun i j=>M i j x) u u))
    (minor:∀i j,∀ᵐx ∂μ,‖M i j x‖^2≤D i x*D j x)(diag:∀ᵐx ∂μ,M 0 0 x=(D 0 x:ℂ))
    (cl:∀j,RowClosed μ (fun i=>M i j))(off:∀ᵐx ∂μ,timeIm x≠0)
    (energy:LocallyIntegrable (fun x=>D 0 x/|timeIm x|^2) μ)
    (positive:∃f:Vec (n+1)→ℝ,0<∫x,f x*D 0 x ∂μ)
    (w e:Fin n→ℕ)(a L:ℕ)(ap:0<a)(lp:0<L)(deg:∀j,w j*e j=L)(t:Fin m→Fin n)(wt:∀i,w (t i)=a)
    (c β:ℝ)(bp:0<β)(bound:∀x∈effective μ D,|timeIm x|≤c*‖selectedIm t (tailVec x)‖)
    (T:Set (Vec n))(tf:T.Finite)(rays:∀x∈effective μ D,timeIm x=0→tailVec x≠0→tailVec x∈weightedSat w T)
    (motion:∀p:ℕ,∀ε:ℝ,∀ep:0<ε,∀shift:ℝ,EntryLaws (fixedRadius w e a L ap lp deg p ep shift) μ M β):False:=by
  let ν:=μ.restrict (effective μ D)
  have ne:ν≪μ:=Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have nz:=matrix_outside μ D M me nn minor
  have dcover:∀ᵐx ∂ν,x∈effective μ D:=ae_restrict_mem (effective_closed μ D).measurableSet
  have good:∀ᵐx ∂ν,x∈goodCylinder n:=by
    filter_upwards [ne.ae_le off,dcover] with x xn xc
    refine ⟨?_,xn⟩;intro zero
    have b:=bound x xc;rw [zero,show selectedIm t 0=0 by ext k;simp [selectedIm],norm_zero,mul_zero] at b
    exact xn (abs_nonpos_iff.mp b)
  have bnd:∀ᵐx ∂ν,|timeIm x|≤c*‖selectedIm t (tailVec x)‖:=dcover.mono bound
  have mli i j:LocallyIntegrable (M i j) ν:=(li i j).mono_measure Measure.restrict_le_self
  have nd:∀ᵐx ∂ν,M 0 0 x=(D 0 x:ℂ):=ne.ae_le diag
  have en:LocallyIntegrable (fun x=>(M 0 0 x).re/|timeIm x|^2) ν:=
    (energy.mono_measure Measure.restrict_le_self).congr (nd.mono fun x hx=>by dsimp only;rw [hx,Complex.ofReal_re])
  obtain ⟨p,ε,ep,flat⟩:=physical_flatness w e a L ap lp deg (effective μ D) (effective_closed μ D) T tf rays
  obtain ⟨shift,protect⟩:=weighted_growth_shift w e a L lp deg t wt c (p:ℂ) ep
  let K:=fixedRadius w e a L ap lp deg p ep shift
  let s:=K.s;let l:=logIm n
  let σ:=angularSix ν M s timeReal l β
  have W:EntryLaws K ν M β:=faithful_entries K μ D M β (motion p ε ep shift) nz
  have B:=W.physical_evidence good mli (ne.ae_le ps) en (compact_selected_time ν t c bnd)
  letI(i:Fin 6):IsFiniteMeasure (σ i):=B.finite i
  have lim:∀ᵐx ∂ν,shellY s l x≤0:=(good.and bnd).mono fun x hx=>protect x hx.1 hx.2
  have upper (u:Vec (n+1)→ℝ):angleOf ν s timeReal l β u (Ioi 0)=0:=
    angular_upper (posMeasure ν u) β _ _ B.my ((withDensity_absolutelyContinuous ν _).ae_le lim)
  have below:∀i,σ i (Ioi 0)=0:=by intro i;fin_cases i <;>apply upper
  obtain ⟨edge,fl⟩:=flat shift
  have curl:σ 4 (Iio edge)=0:=by
    apply flat_angular_null ν (shellLevi M s) β edge _ _ (curvature_meas M mm s).aemeasurable B.my
    apply (withDensity_absolutelyContinuous ν _).ae_le
    exact (good.and dcover).mono fun x hx=>fl M x hx.2 hx.1
  have vanish:=real_time_zero (faithful_closed cl nz) mli (ne.ae_le ps) good w e a L ap lp deg (p:ℂ) ep shift β edge bp
     σ s l rfl rfl B.law below curl (angularSix_psd ν M mm s timeReal l β B.mz B.my (ne.ae_le ps))
     (HermitianPair M l l) rfl (hermitian_meas M mm l l).aemeasurable (B.mz.prodMk B.my).aemeasurable B.joint
  have z:D 0 =ᵐ[ν] 0:=by
    filter_upwards [good,vanish,ne.ae_le diag] with x hx hv hd
    change HermitianPair M (logIm n) (logIm n) x=0 at hv
    rw [time_pair M x hx.2,hd,Complex.ofReal_re,div_eq_zero_iff] at hv
    exact hv.resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero _ (abs_ne_zero.mpr hx.2)))
  obtain ⟨f,fp⟩:=positive
  have tr:=effective_integral μ D (D 0) f ((zero_outside μ D me nn).mono fun x hx h=>hx h 0)
  have ze:(fun x=>f x*D 0 x)=ᵐ[ν](0:Vec (n+1)→ℝ):=z.mono fun x hx=>by simp [hx]
  rw [←tr,integral_congr_ae ze] at fp;simpa using fp
end EAC.ResultI.Weighted15.Shell16
end
