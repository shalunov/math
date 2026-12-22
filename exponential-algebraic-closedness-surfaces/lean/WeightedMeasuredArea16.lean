module
public import WeightedMeasuredDarg16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16
variable {p n b:ℕ}{V:Set (Point n)} {w:WeightedContact V}{ε:ℝ}{U:Set (ℂ×Vec 2)}{O:Set (Vec 3)}{H:Rows b n}{L:ℕ}{c a:Fin b→Fin p}
theorem two_jacs {φ:ℂ→Plane}{z:ℂ}(a:AnalyticAt ℂ φ z)(t:ℂ):
  ENNReal.ofReal (‖deriv φ z‖^2)≤
    ENNReal.ofReal |(fderiv ℝ (fun v=>liftChart t φ v 1) z).det|+
    ENNReal.ofReal |(fderiv ℝ (fun v=>liftChart t φ v 2) z).det|:=by
  have f:HasDerivAt (fun w=>(φ w).1) (deriv φ z).1 z:=(ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z a.differentiableAt.hasDerivAt
  have g:HasDerivAt (fun w=>(φ w).2) (deriv φ z).2 z:=(ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z a.differentiableAt.hasDerivAt
  change _≤ENNReal.ofReal |(fderiv ℝ (fun w=>(φ w).1) z).det|+ENNReal.ofReal |(fderiv ℝ (fun w=>(φ w).2) z).det|
  rw [normalized_jac f.differentiableAt,normalized_jac g.differentiableAt,f.deriv,g.deriv,←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),Prod.norm_def]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total ‖(deriv φ z).1‖ ‖(deriv φ z).2‖ with h|h
  · rw [max_eq_right h];linarith [sq_nonneg ‖(deriv φ z).1‖]
  · rw [max_eq_left h];linarith [sq_nonneg ‖(deriv φ z).2‖]
theorem bank_area_bound (F G:MvPolynomial (Vars p 3 n b) ℂ)
    (E:Fin 3→ℕ)(budget:∀j,LocalAreaBudget w ε U O H L (Fin.succ∘c) (Fin.succ∘a) (fixOld F)
      (rename upVar G) (fun z _=>z j) (E j))
    {t:ℂ}(tn:t≠0)(ts:‖t‖≤1){y:Vec 2}(yu:(t,y)∈U){q:Vec p}(par:∀j,q (c j)=addMap H (restored w t y) j)
    {S T:Set Plane}(B:PatchBank (fiberValue (jointPhysical w) H c a q t F) S)(coord:∀i,∀z∈B.P i,∃j:Bool,(B.C i).τ=coordL j)
    (mt:MeasurableSet T)(ag:∀x∈S∩T,AnalyticAt ℂ (fiberValue (jointPhysical w) H c a q t G) x)
    (guards:∀x∈S∩T,vecClock (t,x)∈O ∧ (t,pairVec x)∈U ∧ dist (pairVec x) y≤ε*‖t‖^L)
    {r:ℝ}{x0:Plane}(ball:S∩T⊆closedBall x0 r):
    B.area T≤((E 1:ℝ≥0∞)+(E 2:ℝ≥0∞))*ENNReal.ofReal (2*r)^2:=by
  let g:=fiberValue (jointPhysical w) H c a q t G
  have A:=bank_scale F G tn ts yu par B coord mt ag guards
  let J(j:Fin 3)(i:ℕ)(z:ℂ):ℝ≥0∞:=ENNReal.ofReal |(fderiv ℝ (fun v=>liftChart t (B.C i).φ v j) z).det|
  have sub(i):B.P i⊆S:=(subset_iUnion B.P i).trans B.total.subset
  have here(i z)(zm:z∈bankPart B T i):(B.C i).φ z∈S∩T:=⟨sub i zm.1.2,zm.2⟩
  have ca(i):AnalyticOnNhd ℂ (liftChart t (B.C i).φ) (bankDom B g i):=fun z m=>lift_analytic ((B.C i).φa z m.1) t
  have hs(j:Fin 3)(i):ContDiffOn ℝ 1 (fun z=>liftChart t (B.C i).φ z j) (bankDom B g i):=fun z hz=>
    ((((ContinuousLinearMap.proj j:Vec 3→L[ℂ]ℂ)).contDiff.contDiffAt.comp z (ca i z hz).contDiffAt).restrict_scalars ℝ).contDiffWithinAt
  have est(j:Fin 3):(∑'i,∫⁻z in bankPart B T i,J j i z)≤E j*ENNReal.ofReal (2*r)^2:=
    coord_area (budget j) A (hs j) (vecClock (t,x0) j) r (fun i z m=>(norm_le_pi_norm (liftChart t (B.C i).φ z-vecClock (t,x0)) j).trans ((lift_distance t).trans (ball (here i z m))))
  have add(i): (∫⁻z in bankPart B T i,ENNReal.ofReal (‖deriv (B.C i).φ z‖^2))≤
      (∫⁻z in bankPart B T i,J 1 i z)+(∫⁻z in bankPart B T i,J 2 i z):=by
    let P:=bankPart B T i;have mp:MeasurableSet P:=meas_part (B.pm i) ((B.C i).φa.continuousOn.mono inter_subset_left) mt
    have ap:AnalyticOnNhd ℂ (liftChart t (B.C i).φ) P:=fun z m=>ca i z (A.charts.sub i m)
    have jm(j:Fin 3):AEMeasurable (J j i) (volume.restrict P):=by
      have ac:AnalyticOnNhd ℂ (fun v=>liftChart t (B.C i).φ v j) P:=fun z h=>analyticAt_pi_iff.mp (ap z h) j
      have m:AEMeasurable (fun v=>‖deriv (fun u=>liftChart t (B.C i).φ u j) v‖^2) (volume.restrict P):=(ac.deriv.continuousOn.aemeasurable mp).norm.pow_const _
      apply m.ennreal_ofReal.congr;filter_upwards [self_mem_ae_restrict mp] with z zm
      exact congrArg ENNReal.ofReal (normalized_jac (ac z zm).differentiableAt).symm
    rw [←lintegral_add_left' (jm 1)]
    apply lintegral_mono_ae;filter_upwards [self_mem_ae_restrict mp] with z zm using two_jacs ((B.C i).φa z zm.1.1) t
  rw [PatchBank.area,B.density_apply _ mt,PatchBank.action,add_mul]
  exact (ENNReal.tsum_le_tsum add).trans ((ENNReal.tsum_add).symm ▸ add_le_add (est 1) (est 2))
end EAC.ResultI.Weighted15.Divisor16
end
