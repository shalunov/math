module
public import OrdinarySharedTime16
public import OrdinaryFaithfulBank16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ContDiff ComplexConjugate CompactlySupported
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {p n d:ℕ}{W:Set (Point (n+1))}{L:Layout W d}{C:Catalogue L}{S:Set (Vec (p+1))}{π:Vec (p+1)→L[ℂ]Vec 3}
   {U:Ultrafilter ℕ}{A:Rows 2 (n+1)}{R:Branch (p+1) (n+1)}{B:TraceBank S π}
theorem restrict_motion (μ:Measure (Vec (p+1)))(M:Vec (p+1)→ℂ)(li:LocallyIntegrable M μ)(T:Vec (p+1)≃ₜ Vec (p+1))(c:ℂ)
    (pres:∀x,timeIm (T x)≠0↔timeIm x≠0)(law:∀g:C_c(Vec (p+1),ℝ),(∫x,(g x:ℂ)*M x ∂μ)=c*∫x,(g (T x):ℂ)*M x ∂μ)
    (g:C_c(Vec (p+1),ℝ)):
    (∫x in {x|timeIm x≠0},(g x:ℂ)*M x ∂μ)=c*∫x in {x|timeIm x≠0},(g (T x):ℂ)*M x ∂μ:=by
  let k:=fun (j:ℕ)(x:Vec (p+1))=>logMask ((j:ℝ)+1) (timeIm x)
  let g':=fun j:ℕ=>(⟨⟨fun x=>k j x*g x,((logMask_smooth (by positivity)).continuous.comp timeIm.continuous).mul g.continuous⟩,g.hasCompactSupport.mul_left⟩:C_c(Vec (p+1),ℝ))
  have ig:Integrable (fun x=>(g x:ℂ)*M x) μ:=li.integrable_smul_left_of_hasCompactSupport (Complex.continuous_ofReal.comp g.continuous) (g.hasCompactSupport.comp_left Complex.ofReal_zero)
  have it:Integrable (fun x=>(g (T x):ℂ)*M x) μ:=li.integrable_smul_left_of_hasCompactSupport (Complex.continuous_ofReal.comp (g.continuous.comp T.continuous)) ((g.hasCompactSupport.comp_homeomorph T).comp_left Complex.ofReal_zero)
  have h:=mask_integral_limit μ timeIm timeIm.continuous.measurable _ ig
  have h':=(mask_integral_limit μ (timeIm∘T) (timeIm.continuous.comp T.continuous).measurable _ it).const_mul c
  have z:{x:Vec (p+1)|(timeIm∘T) x≠0}={x|timeIm x≠0}:=Set.ext pres
  rw [z] at h'
  apply tendsto_nhds_unique h (h'.congr _);intro j
  have eq:=law (g' j)
  change (∫x,((k j x*g x:ℝ):ℂ)*M x ∂μ)=c*∫x,((k j (T x)*g (T x):ℝ):ℂ)*M x ∂μ at eq
  simpa only [Complex.ofReal_mul,mul_assoc,k,Function.comp_def] using eq.symm
theorem GramBank.restricted_scale (G:GramBank U C A R B)(i j:Fin (p+1))(g:C_c(Vec (p+1),ℝ))(a:ℝ)(ap:0<a):
    (∫x in {x|timeIm x≠0},(g x:ℂ)*G.M i j x ∂G.μ)=(a^4:ℂ)*∫x in {x|timeIm x≠0},(g ((a:ℂ) • x):ℂ)*G.M i j x ∂G.μ:=by
  let T:Vec (p+1) ≃ₜ Vec (p+1):=Homeomorph.smul (Units.mk0 (a:ℂ) (Complex.ofReal_ne_zero.mpr ap.ne'))
  apply restrict_motion G.μ (G.M i j) (G.localM i j) T
  · intro x;change ((a:ℂ)*x 0).im≠0 ↔ (x 0).im≠0;simp [Complex.mul_im,ap.ne']
  · intro f;rw [show (T:Vec (p+1)→Vec (p+1))=fun x=>(a:ℂ) • x from rfl];simpa only [Complex.real_smul,Complex.ofReal_pow] using G.covariance i j f a ap
variable {X:Set (Vec (n+1))}{ρ:Vec (n+1)→L[ℂ]Vec 2}{T:TraceBank (cylinder X) (cylinderLinear ρ)}{H:Branch ((n+1)+1) (n+1)}
theorem GramBank.restricted_shift (G:GramBank U C A H T)(i j:Fin ((n+1)+1))(g:C_c(Vec ((n+1)+1),ℝ))(b:ℝ):
    (∫x in {x|timeIm x≠0},(g x:ℂ)*G.M i j x ∂G.μ)=∫x in {x|timeIm x≠0},(g (x+timeOffset (n+1) b):ℂ)*G.M i j x ∂G.μ:=by
  let E:=Homeomorph.addRight (timeOffset (n+1) b)
  rw [←one_mul (∫x in {x|timeIm x≠0},(g (x+timeOffset (n+1) b):ℂ)*G.M i j x ∂G.μ)]
  apply restrict_motion G.μ (G.M i j) (G.localM i j) E
  · intro x;change (x 0+(b:ℂ)).im≠0↔(x 0).im≠0;simp
  · intro f;rw [one_mul];exact (G.translate_matrix i j b (fun x=>(f x:ℂ)) (Complex.continuous_ofReal.comp f.continuous) (f.hasCompactSupport.comp_left Complex.ofReal_zero)).symm
end EAC.ResultI.StrictCone.Newton16
end
