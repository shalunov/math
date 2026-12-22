module
public import OrdinarySupportGeometry16
public import OrdinaryRestrictedMotion16
public import StrictCompactShellIdentities16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal ContDiff CompactlySupported
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14 Freeze15
structure OrdinaryShellInputs (n:ℕ) where
  μ:Measure (Vec (n+1))
  finite:IsFiniteMeasure μ
  M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ
  D:Fin (n+1)→Vec (n+1)→ℝ
  pos:∀i x,0≤D i x
  meas:∀i j,Measurable (M i j)
  measurableD:∀i,Measurable (D i)
  loc:∀i j,LocallyIntegrable (M i j) μ
  localD:∀i,LocallyIntegrable (D i) μ
  diag:∀i,∀ᵐx ∂μ,M i i x=(D i x:ℂ)
  gram:∀ᵐx ∂μ,∀v,PositiveValue (Weighted15.rowForm (fun i j=>M i j x) v v)
  closed:∀j,RowClosed μ (fun i=>M i j)
  good:∀ᵐx ∂μ,x∈Shell16.goodCylinder n
  energy:LocallyIntegrable (fun x=>D 0 x / |timeIm x|^2) μ
  positive:∃g:C_c(Vec (n+1),ℝ),tsupport g⊆Shell16.goodCylinder n ∧ (∀x,0≤g x) ∧ 0<∫x,D 0 x*g x ∂μ
  growth:∃c:ℝ,0≤c ∧ ∀x∈μ.support,|timeIm x|≤c*‖tailVec x‖
  rays:∃T:Set (Vec n),T.Finite ∧ ∀x∈μ.support,timeIm x=0→tailVec x≠0→tailVec x∈weightedSat (fun _=>1) T
  scale:∀i j,∀g:C_c(Vec (n+1),ℝ),∀a:ℝ,0<a→(∫x,(g x:ℂ)*M i j x ∂μ)=(a^4:ℂ)*∫x,(g ((a:ℂ) • x):ℂ)*M i j x ∂μ
  shift:∀i j,∀g:C_c(Vec (n+1),ℝ),∀b:ℝ,(∫x,(g x:ℂ)*M i j x ∂μ)=∫x,(g (x+timeOffset n b):ℂ)*M i j x ∂μ
variable {d n:ℕ}{W:Set (Point (d+2))}{X:Set (Vec (d+2))}
theorem actual_row_banks {X:Set (Vec n)}(pr:ClosedPrime X)(up:¬AtLeast X id 3)(A:Rows 2 n)(dom:Dominant X (addMap A)):
    let π:Vec n→L[ℂ]Vec 2:=(integralRows A).toContinuousLinearMap
    Nonempty (TraceBank X π) ∧ Nonempty (TraceBank (cylinder X) (cylinderLinear π)) ∧ CycleClosed (cylinder X) (cylProjection π):=by
  intro π
  let P:=fun i=>rowPolynomial (A i)
  have pe:(fun x:Vec n=>fun i=>MvPolynomial.eval x (P i))=π:=funext fun x=>funext fun i=>(eval_row (A i) x).trans (congrFun (integralRows_apply A x).symm i)
  have d:Dominant X (fun x i=>MvPolynomial.eval x (P i)):=by
    rw [pe];have h:(π:Vec n→Vec 2)=addMap A:=funext fun x=>integralRows_apply A x;exact h ▸ dom
  have z:=cylinder_cycle_data pr up P d
  dsimp only at z;rw [pe] at z;refine ⟨z.1,?_,z.2.2⟩
  obtain ⟨u,fu⟩:∃u:Vec 2,Nonempty (FiberFrame X (addMap A) u):=(frame_ae_rows X pr up A dom).exists
  have eq:⇑π=addMap A:=funext fun x=>integralRows_apply A x
  rw [←eq] at fu
  apply partition_frame_base
  have f:=Classical.choice fu
  have fr:=f.liftTime 0
  rw [show ⇑(cylinderLinear π)=cylProjection π from funext (cylinderLinear_apply π)]
  exact ⟨_,⟨fr⟩⟩
theorem actual_shell_inputs (m:Model W d)(ih:Fin d)(pr:ClosedPrime X)(up:¬AtLeast X id 3)(cone:∀x∈X,∀c:ℂ,c≠0→c • x∈X)
    (gd:GoodDirection W X)(no:¬OrdinarySheet W X):Nonempty (OrdinaryShellInputs (d+2)):=by
  obtain ⟨L⟩:=actual_layout m;obtain ⟨C₀⟩:=common_catalogue L;obtain ⟨C,sim,_,_⟩:=C₀.simple
  obtain ⟨D,_,den,F,ff,geom⟩:=C.support_world m ih pr up cone no
  obtain ⟨A,i,hi,dom,jp,v,vd,g,gs,nn,pos⟩:=C.shared_positive_slab m ih pr up cone gd D den
  obtain ⟨⟨B⟩,⟨T⟩,cl⟩:=actual_row_banks pr up A dom
  let U:Ultrafilter ℕ:=Ultrafilter.of atTop
  have late:(U:Filter ℕ)≤atTop:=Ultrafilter.of_le atTop
  have con:∀q:ℂ,q≠0→∀x∈cylinder X,q • x∈cylinder X:=fun c nz x hx=>cone (tailVec x) hx c nz
  have pc:=cylinder_prime pr;have uc:=cylinder_dim_upper up
  obtain ⟨G,faith,md⟩:=faithful_gramBank pc uc con C A (timeShear v) T U late
  let off:Set (Vec ((d+2)+1)):={x|timeIm x≠0}
  have mo:MeasurableSet off:=(isOpen_ne_fun timeIm.continuous continuous_const).measurableSet
  let μ:=G.μ.restrict off
  letI:=G.finite
  have E:=G.entryMeans pc uc m
  let π:Vec (d+2)→L[ℂ]Vec 2:=(integralRows A).toContinuousLinearMap
  have equiv:⇑(cylinderLinear π)=cylProjection π:=funext (cylinderLinear_apply π)
  rw [equiv] at E
  have dg:=G.diag_eq pc uc m;have minor:=G.minor pc uc m
  have O:=C.off_wall m ih late sim pr up cone no B cl A i.val.2.property jp v G.μ G.M G.localM G.diag (fun k=>G.localD _) dg minor (c:=4) (by norm_num) E
  have bc ε (ep:0<ε):BiClosed (C.displacedField A v ε):=ordinary_biclosed C m ih sim _ _ _ ((nrKernel_smooth ε).of_le (by simp)) _ (fullKernel_compact _ ep) (fullKernel_smooth ..) _
  have all:=E.rows pc uc cl bc G.μ G.M (by norm_num:(4:ℂ)≠0)
  have energy:=time_energy_of_curvature G.μ (fun k=>G.M k 0) (fun k=>G.localM k 0) (all 0) (G.diag 0) (dg 0) (G.localD _) G.diag (fun k=>G.localD _) (fun k=>(minor k 0).mono fun x hx=>⟨hx.2.1,hx.1,mul_comm (G.diag k x) (G.diag 0 x) ▸ hx.2.2⟩) O.1
  obtain ⟨c,cn,bd,ray⟩:=geom v vd
  let Z:=C.traceLocus (cylinder X) (timeShear v)
  have subset:∀ᵐx ∂μ,x∈Z ∩ off:=(ae_restrict_of_ae (G.faithful_locus faith late (StrictCone.prime_usual_closed pc) i.val.2.property jp)).and (ae_restrict_mem mo)
  have bound:∀ᵐx ∂μ,|timeIm x|≤c*‖tailVec x‖:=subset.mono fun x h=>bd x h.1
  have wall:∀ᵐx ∂μ,x∈Shell16.goodCylinder (d+2):=by
    filter_upwards [subset,bound] with x h lim
    refine ⟨?_,h.2⟩;intro z;change Weighted15.tailVec x=0 at z
    change |timeIm x|≤c*‖Weighted15.tailVec x‖ at lim
    rw [z,norm_zero,mul_zero] at lim;exact h.2 (abs_nonpos_iff.mp lim)
  have nz:0<∫x,G.diag 0 x*g x ∂μ:=by
    rw [show (∫x,G.diag 0 x*g x ∂μ)=∫x,G.diag 0 x*g x ∂G.μ from setIntegral_eq_integral_of_forall_compl_eq_zero fun x nx=>by rw [show g x=0 from image_eq_zero_of_notMem_tsupport (fun supp=>nx (gs supp).2),mul_zero]]
    exact pos T U late G
  refine ⟨⟨μ,inferInstance,G.M,G.diag,(fun _ _=>G.positive _ _),?_,(fun k=>md _),(fun k j=>(G.localM k j).mono_measure Measure.restrict_le_self),(fun _=>(G.localD _).mono_measure Measure.restrict_le_self),(fun k=>ae_restrict_of_ae (dg k)),ae_restrict_of_ae (G.full_positive pc uc m),O.2,wall,energy.mono_measure Measure.restrict_le_self,⟨g,gs,nn,nz⟩,⟨c,cn,?_⟩,⟨F,ff,?_⟩,G.restricted_scale,G.restricted_shift⟩⟩
  · intro k j;apply Finset.measurable_sum;intro a _;exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (md _))
  · exact Measure.support_subset_of_isClosed (isClosed_le timeIm.continuous.abs (continuous_const.mul ((continuous_pi (fun i:Fin (d+2)=>continuous_apply i.succ)).norm))) bound
  · intro x hx;exact ray x (Measure.support_subset_of_isClosed isClosed_closure (mem_of_superset subset subset_closure) hx)
end EAC.ResultI.StrictCone.Newton16
end
