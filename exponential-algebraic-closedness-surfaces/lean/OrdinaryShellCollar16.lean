module
public import OrdinaryShellLocal16
public import StrictShellTimePair16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ}
def LocalSigns {X Y:Type*} [MeasurableSpace X][MeasurableSpace Y][TopologicalSpace Y]
    (μ:Measure X)(Z:X→Y)(u:X→ℝ):Prop:=
    IsFiniteMeasureOnCompacts ((posMeasure μ u).map Z) ∧
    IsFiniteMeasureOnCompacts ((posMeasure μ (fun x=>-u x)).map Z)
theorem localSigns_of_compact {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y][TopologicalSpace Y][T2Space Y][BorelSpace Y]
    {μ:Measure X}{Z:X→Y}(zm:Measurable Z)(u:X→ℝ)
    (int:∀K:Set Y,IsCompact K→IntegrableOn u (Z ⁻¹' K) μ):LocalSigns μ Z u:=by
  have one (v:X→ℝ)(hi:∀K:Set Y,IsCompact K→IntegrableOn v (Z ⁻¹' K) μ):IsFiniteMeasureOnCompacts ((posMeasure μ v).map Z):=by
    constructor;intro K kc
    rw [Measure.map_apply zm kc.measurableSet,posMeasure,withDensity_apply _ (zm kc.measurableSet)]
    exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt (hi K kc).hasFiniteIntegral
  exact ⟨one _ int,one _ (fun K kc=>(int K kc).neg)⟩
theorem projected_collar {μ:Measure (Vec (n+1))}(S:Vec n→ℝ)
    (ann:∀I:Set ℝ,IsCompact I→∃K:Set (Vec n),IsCompact K ∧ (∀z∈K,z≠0) ∧ ∀z≠0,S z∈I→z∈K)
    (time:∀K:Set (Vec n),IsCompact K→∃T:ℝ,∀ᵐx ∂μ,tailVec x∈K→|timeIm x|≤T)
    (good:∀ᵐx ∂μ,tailVec x≠0){Q:Set (ℝ×ℝ)}(qc:IsCompact Q):
    ∃C:Set (Vec (n+1)),IsCompact C ∧ (∀x∈C,tailVec x≠0) ∧ ∀ᵐx ∂μ,(S (tailVec x),timeReal x)∈Q→x∈C:=by
  obtain ⟨K,kc,kn,cov⟩:=ann _ (qc.image continuous_fst)
  obtain ⟨T,bd⟩:=time K kc
  let E:=fun r:(ℝ×ℝ)×Vec n=>timePair (⟨r.1.1,r.1.2⟩:ℂ) r.2
  have ec:Continuous E:=by
    apply continuous_pi;intro i;refine Fin.cases ?_ (fun j=>?_) i
    · exact Complex.equivRealProdCLM.symm.continuous.comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  refine ⟨E '' (((Prod.snd '' Q)×ˢIcc (-T) T)×ˢK),(((qc.image continuous_snd).prod isCompact_Icc).prod kc).image ec,?_,?_⟩
  · rintro _ ⟨⟨⟨b,r⟩,z⟩,h,rfl⟩;exact kn _ h.2
  · filter_upwards [good,bd] with x xn h;intro rect
    have xk:=cov (tailVec x) xn ⟨_,rect,rfl⟩
    refine ⟨((timeReal x,timeIm x),tailVec x),⟨⟨⟨_,rect,rfl⟩,abs_le.mp (h xk)⟩,xk⟩,?_⟩
    funext i;refine Fin.cases ?_ (fun j=>rfl) i;rfl
structure SixLocal {μ:Measure (Vec (n+1))}(M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)(s b l:Vec (n+1)→ℝ):Prop where
  E:LocalSigns μ (shellZ s b) (HermitianPair M s s)
  C:LocalSigns μ (shellZ s b) (HermitianPair M l s)
  F:LocalSigns μ (shellZ s b) (HermitianPair M l l)
  U:LocalSigns μ (shellZ s b) (shellLevi M s)
  Bs:LocalSigns μ (shellZ s b) (HermitianPair M b s)
  Bl:LocalSigns μ (shellZ s b) (HermitianPair M b l)
/-- Physical compact collars for BOTH signs of all six contracted shell
measures. No compact angular cut and no positive lower bound on |Im t|. -/
theorem six_local {μ:Measure (Vec (n+1))}{M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ}
    (li:∀i j,LocallyIntegrable (M i j) μ)(pos:∀ᵐx ∂μ,∀v,PositiveValue (rowForm (fun i j=>M i j x) v v))
    (good:∀ᵐx ∂μ,x∈goodCylinder n)(energy:LocallyIntegrable (fun x=>(M 0 0 x).re/|timeIm x|^2) μ)
    (time:∀K:Set (Vec n),IsCompact K→∃T:ℝ,∀ᵐx ∂μ,tailVec x∈K→|timeIm x|≤T)
    (w e:Fin n→ℕ)(a L:ℕ)(ap:0<a)(lp:0<L)(deg:∀i,w i*e i=L)(p:ℂ){ε:ℝ}(ep:0<ε)(shift:ℝ):
    SixLocal (μ:=μ) M (spatialRadius e p ε a L shift) timeReal (logLinear timeIm):=by
  let S:=fun z:Vec n=>flatRadius e p ε a L z+shift
  let s:=spatialRadius e p ε a L shift
  let l:=logLinear (timeIm (n:=n))
  have sm(z:Vec n)(nz:z≠0):ContDiffAt ℝ ∞ S z:=(flat_radius_smooth e p ep a L nz).add contDiffAt_const
  have ann(I:Set ℝ):=spatial_shell (I:=I) w e L lp deg S (a:ℝ) (by exact_mod_cast ap) (fun z nz=>(sm z nz).continuousAt)
     (fun z nz t=>by
       have ex:=flat_radius_scale w e L lp deg p (Real.exp t:ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') ep a nz
       simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_exp] at ex
       dsimp only [S];rw [ex];ring)
  let T:=ContinuousLinearMap.pi (R:=ℝ) (fun i:Fin n=>ContinuousLinearMap.proj (φ:=fun _:Fin (n+1)=>ℂ) i.succ)
  have js(x:Vec (n+1))(hx:tailVec x≠0):ContDiffAt ℝ ∞ s x:=(sm _ hx).comp x T.contDiff.contDiffAt
  have jb(x:Vec (n+1)):ContDiffAt ℝ ∞ timeReal x:=Complex.reCLM.contDiff.contDiffAt.comp x
     (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (n+1)=>ℂ) 0).contDiff.contDiffAt
  have zm:Measurable (shellZ s timeReal):=by
    have ms:Measurable S:=measurable_of_continuousOn_compl_singleton 0 (fun x hx=>(sm _ hx).continuousAt.continuousWithinAt)
    exact (ms.comp T.continuous.measurable).prodMk (continuous_iff_continuousAt.mpr fun x=>(jb x).continuousAt).measurable
  have fi:LocallyIntegrable (HermitianPair M l l) μ:=by
    apply (energy.smul (1/4:ℝ)).congr
    filter_upwards [good] with x hx
    change (1/4)*((M 0 0 x).re/|timeIm x|^2) = HermitianPair M (logLinear timeIm) (logLinear timeIm) x;rw [time_pair M x hx.2];ring
  have liftZ (u:Vec (n+1)→ℝ)(hi:∀K:Set (Vec (n+1)),IsCompact K→(∀x∈K,tailVec x≠0)→IntegrableOn u K μ):LocalSigns μ (shellZ s timeReal) u:=by
    apply localSigns_of_compact zm;intro Q qc
    obtain ⟨K,kc,kn,co⟩:=projected_collar S ann time (good.mono fun x hx=>hx.1) qc
    exact (hi _ kc kn).mono_set_ae co
  have allC (K:Set (Vec (n+1)))(kc:IsCompact K)(kn:∀x∈K,tailVec x≠0):=six_compact li pos s timeReal l fi kc (fun x hx=>js _ (kn _ hx)) (fun x _=>jb x)
  exact ⟨liftZ _ (fun k h q=>(allC k h q).1),liftZ _ (fun k h q=>(allC k h q).2.1),
    liftZ _ (fun k h q=>(allC k h q).2.2.1),liftZ _ (fun k h q=>(allC k h q).2.2.2.1),
    liftZ _ (fun k h q=>(allC k h q).2.2.2.2.1),liftZ _ (fun k h q=>(allC k h q).2.2.2.2.2)⟩
end EAC.ResultI.Weighted15.Shell16
end
