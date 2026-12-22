module
public import StrictShellTimePair16
public import StrictOrdinaryGrowth16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace EAC.ResultI.Weighted15.Shell16
open StrictCone.Newton16
variable {n:ℕ}
theorem physical_time_nonzero (Q:OrdinaryShellInputs n):
    ¬ HermitianPair Q.M (logLinear timeIm) (logLinear timeIm) =ᵐ[Q.μ] 0:=by
  intro vanish
  have no:Q.D 0 =ᵐ[Q.μ] 0:=by
    filter_upwards [Q.good,vanish,Q.diag 0] with x good zero diagonal
    change HermitianPair Q.M (logLinear timeIm) (logLinear timeIm) x=0 at zero
    rw [time_pair Q.M x good.2,diagonal,Complex.ofReal_re,div_eq_zero_iff] at zero
    exact zero.resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero _ (abs_ne_zero.mpr good.2)))
  obtain ⟨g,_,_,pos⟩:=Q.positive
  have e:(fun x=>Q.D 0 x*g x)=ᵐ[Q.μ](0:Vec (n+1)→ℝ):=no.mono fun x hx=>by simp [hx]
  rw [integral_congr_ae e] at pos;simpa using pos
theorem angular_upper {X:Type*}[MeasurableSpace X](ν:Measure X)(β:ℝ)(Z:X→ℝ×ℝ)(Y:X→ℝ)(my:Measurable Y)
    (bd:∀ᵐx ∂ν,Y x≤0):shellAngularMeasure ν β Z Y (Ioi 0)=0:=by
  rw [shellAngularMeasure,Measure.map_apply my measurableSet_Ioi]
  apply withDensity_absolutelyContinuous _ _
  change ν {x | 0<Y x}=0
  simpa only [not_le] using ae_iff.mp bd
theorem ordinary_angular_upper (Q:OrdinaryShellInputs n)(p:ℂ){ε:ℝ}(ep:0<ε):
    ∃shift:ℝ,let s:=spatialRadius (fun _=>1) p ε 1 1 shift
              let Y:=shellY s (logLinear timeIm)
              ∀(ν:Measure (Vec (n+1)))(β:ℝ),ν≪Q.μ→Measurable Y→shellAngularMeasure ν β (shellZ s timeReal) Y (Ioi 0)=0:=by
  obtain ⟨shift,bound⟩:=ordinary_growth_shift Q p ep
  refine ⟨shift,?_⟩;intro s Y ν β ac my
  apply angular_upper ν β _ Y my
  exact ac.ae_le ((Q.good.and (Measure.support_mem_ae (μ:=Q.μ))).mono fun x hx=>bound x hx.2 hx.1)
end EAC.ResultI.Weighted15.Shell16
end
