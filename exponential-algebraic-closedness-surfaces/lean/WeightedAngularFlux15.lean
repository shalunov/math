module
public import WeightedAngularRN15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace EAC.ResultI.Weighted15

def angularPair (P N:Measure ℝ) (f:ℝ→ℝ):ℝ :=(∫x,f x ∂P)-(∫x,f x ∂N)

theorem angular_test_pair (P N μ:Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure N] [IsFiniteMeasure μ]
    (hp:P≪μ) (hn:N≪μ) (f:ℝ→ℝ)
    (ip:Integrable (fun x=>f x*angularRN P μ x) μ) (in_:Integrable (fun x=>f x*angularRN N μ x) μ) :
    (∫x,f x*(angularRN P μ x-angularRN N μ x) ∂μ)=angularPair P N f:=by
  simp only [mul_sub];rw [integral_sub ip in_,angular_rn_mul _ _ hp,angular_rn_mul _ _ hn,angularPair]

theorem angular_flux_integrals (μ E P N F:Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure E] [IsFiniteMeasure P] [IsFiniteMeasure N] [IsFiniteMeasure F]
    (he:E≪μ) (hp:P≪μ) (hn:N≪μ) (hf:F≪μ) (su:∀ᵐ y ∂μ,y≤0)
    (β:ℝ) (g:ℝ→ℝ) (tg:ShellTest g) :
    let C:=fun y=>angularRN P μ y-angularRN N μ y
    ((∫x,firstFlux β g (angularRN E μ) C x ∂μ)=
      β*(∫x,g x ∂E)+(∫x,deriv g x ∂E)-angularPair P N (deriv g)) ∧
    ((∫x,secondFlux β g C (angularRN F μ) x ∂μ)=
      β*angularPair P N g+angularPair P N (deriv g)+(∫x,g x ∂F)-(∫x,deriv g x ∂F)):=by
  let C:=fun y=>angularRN P μ y-angularRN N μ y
  have ic:Integrable C μ:=(angular_rn_integrable P μ).sub (angular_rn_integrable N μ)
  obtain ⟨ce,de⟩:=shell_test_products su tg (angular_rn_integrable E μ)
  obtain ⟨cc,dc⟩:=shell_test_products su tg ic
  obtain ⟨cf,df⟩:=shell_test_products su tg (angular_rn_integrable F μ)
  obtain ⟨cp,dp⟩:=shell_test_products su tg (angular_rn_integrable P μ)
  obtain ⟨cn,dn⟩:=shell_test_products su tg (angular_rn_integrable N μ)
  have gc: (∫x,g x*C x ∂μ)=angularPair P N g:=angular_test_pair _ _ _ hp hn _ cp cn
  have gd: (∫x,deriv g x*C x ∂μ)=angularPair P N (deriv g):=angular_test_pair _ _ _ hp hn _ dp dn
  change ((∫x,firstFlux β g (angularRN E μ) C x ∂μ)=_) ∧ ((∫x,secondFlux β g C (angularRN F μ) x ∂μ)=_)
  constructor
  · have eq: firstFlux β g (angularRN E μ) C = fun x=>(β*(g x*angularRN E μ x)+deriv g x*angularRN E μ x)-deriv g x*C x:=by
      funext x;dsimp [firstFlux];ring
    rw [eq,integral_sub (f:=fun x=>β*(g x*angularRN E μ x)+deriv g x*angularRN E μ x) ((ce.const_mul _).add de) dc,
      integral_add (ce.const_mul β) de,integral_const_mul,angular_rn_mul _ _ he,angular_rn_mul _ _ he,gd]
  · have eq:secondFlux β g C (angularRN F μ) = fun x=>(β*(g x*C x)+deriv g x*C x)+(g x*angularRN F μ x-deriv g x*angularRN F μ x):=by
      funext x;dsimp [secondFlux];ring
    rw [eq,integral_add (f:=fun x=>β*(g x*C x)+deriv g x*C x) (g:=fun x=>g x*angularRN F μ x-deriv g x*angularRN F μ x)
      ((cc.const_mul _).add dc) (cf.sub df),integral_add (cc.const_mul β) dc,integral_sub cf df,integral_const_mul,
      angular_rn_mul _ _ hf,angular_rn_mul _ _ hf,gc,gd];ring
end EAC.ResultI.Weighted15
end
