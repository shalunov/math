module
public import WeightedClockCurveParts16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16
variable {p n b:ℕ}{V:Set (Point n)} {w:WeightedContact V}{ε:ℝ}{U:Set (ℂ×Vec 2)}{O:Set (Vec 3)}{H:Rows b n}{L:ℕ}{c a:Fin b→Fin p}
def PatchBank.darg {F:Plane→ℂ}{S:Set Plane}(B:PatchBank F S)(χ:Plane→ℝ)(G:Plane→ℂ):Measure Plane:=B.densityMeasure (fun q v=>|ambientFlux χ G q v|)
def onClock (f:Vec 3→ℝ)(t:ℂ)(x:Plane):ℝ:=f (vecClock (t,x))
theorem lift_distance {x y:Plane}(t:ℂ):‖vecClock (t,x)-vecClock (t,y)‖≤dist x y:=by
  apply (pi_norm_le_iff_of_nonneg dist_nonneg).mpr;intro i;fin_cases i
  · change ‖t-t‖≤_;simp
  · change ‖x.1-y.1‖≤_;rw [←dist_eq_norm,Prod.dist_eq];exact le_max_left .. 
  · change ‖x.2-y.2‖≤_;rw [←dist_eq_norm,Prod.dist_eq];exact le_max_right ..
theorem bank_scale (F G:MvPolynomial (Vars p 3 n b) ℂ){t:ℂ}(tn:t≠0)(ts:‖t‖≤1){y:Vec 2}(yu:(t,y)∈U)
    {q:Vec p}(par:∀j,q (c j)=addMap H (restored w t y) j){S T:Set Plane}
    (B:PatchBank (fiberValue (jointPhysical w) H c a q t F) S)(coord:∀i,∀z∈B.P i,∃j:Bool,(B.C i).τ=coordL j)
    (mt:MeasurableSet T)(ag:∀x∈S∩T,AnalyticAt ℂ (fiberValue (jointPhysical w) H c a q t G) x)
    (guards:∀x∈S∩T,vecClock (t,x)∈O ∧ (t,pairVec x)∈U ∧ dist (pairVec x) y≤ε*‖t‖^L):
    ScaleParts (ε:=ε) (U:=U) (O:=O) (w:=w) (H:=H) (L:=L) (c:=Fin.succ∘c) (a:=Fin.succ∘a) (F:=fixOld F)
      t y (Fin.cons t q) (fun i=>liftChart t (B.C i).φ) (bankDom B (fiberValue (jointPhysical w) H c a q t G)) (bankPart B T):=by
  refine ⟨tn,ts,yu,par,?_,?_⟩
  · rw [fixedRoot_eq];exact lift_parts B coord mt ag t
  · intro i z zm;have sub:B.P i⊆S:=(subset_iUnion B.P i).trans B.total.subset
    have g:=guards _ ⟨sub zm.1.2,zm.2⟩
    exact ⟨g.1,rfl,g.2⟩
theorem bank_flux_bound (F G:MvPolynomial (Vars p 3 n b) ℂ)
    (E:Bool→Axes 3→ℕ)(budget:∀h:Bool,∀e:Axes 3,LocalAreaBudget w ε U O H L (Fin.succ∘c) (Fin.succ∘a) (fixOld F)
      (rename upVar G) (anglePair e.1 (axisPhase e.2) (rotor h)) (E h e))
    {t:ℂ}(tn:t≠0)(ts:‖t‖≤1){y:Vec 2}(yu:(t,y)∈U){q:Vec p}(par:∀j,q (c j)=addMap H (restored w t y) j)
    {S T:Set Plane}(B:PatchBank (fiberValue (jointPhysical w) H c a q t F) S)(coord:∀i,∀z∈B.P i,∃j:Bool,(B.C i).τ=coordL j)
    (mt:MeasurableSet T)(ag:∀x∈S∩T,AnalyticAt ℂ (fiberValue (jointPhysical w) H c a q t G) x)
    (guards:∀x∈S∩T,vecClock (t,x)∈O ∧ (t,pairVec x)∈U ∧ dist (pairVec x) y≤ε*‖t‖^L)
    (f:Vec 3→ℝ)(sc:ContDiff ℝ 2 f){k r:ℝ}(kp:0≤k)(bd:∀x∈S∩T,‖fderiv ℝ f (vecClock (t,x))‖≤k){x0:Plane}
    (ball:S∩T⊆closedBall x0 r):
    B.darg (onClock f t) (fiberValue (jointPhysical w) H c a q t G) T≤
      ENNReal.ofReal k*((∑e:Axes 3,(E false e:ℝ≥0∞))+(∑e:Axes 3,(E true e:ℝ≥0∞)))*(ENNReal.ofReal (2*r)*ENNReal.ofReal (2*Real.pi)):=by
  let g:=fiberValue (jointPhysical w) H c a q t G
  have sub(i):B.P i⊆S:=(subset_iUnion B.P i).trans B.total.subset
  have here(i z)(zm:z∈bankPart B T i):(B.C i).φ z∈S∩T:=⟨sub i zm.1.2,zm.2⟩
  have A:=bank_scale F G tn ts yu par B coord mt ag guards
  have ca(i):AnalyticOnNhd ℂ (liftChart t (B.C i).φ) (bankDom B g i):=fun z m=>lift_analytic ((B.C i).φa z m.1) t
  have ga(i):AnalyticOnNhd ℂ (g∘(B.C i).φ) (bankDom B g i):=fun z m=>AnalyticAt.comp m.2 ((B.C i).φa z m.1)
  have use:=physical_darg E budget A (fun i=>g∘(B.C i).φ)
    (fun i z=>(read_up (jointPhysical w) H c a q t (liftChart t (B.C i).φ z) G).symm) ca ga f
    (fun i z _=>sc.differentiable (by decide) _) k kp (fun i z m=>bd _ (here i z m)) (vecClock (t,x0)) r
    (fun i z m=>(lift_distance t).trans (ball (here i z m)))
  apply le_trans _ use;apply le_of_eq
  rw [PatchBank.darg,B.density_apply _ mt,PatchBank.action]
  apply tsum_congr;intro i;apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict (meas_part (B.pm i) ((B.C i).φa.continuousOn.mono inter_subset_left) mt)] with z m
  let γ:Plane→Vec 3:=fun x=>vecClock (t,x)
  have d:AnalyticAt ℂ γ ((B.C i).φ z):=by
    apply analyticAt_pi_iff.mpr;intro j;fin_cases j
    · exact analyticAt_const
    · exact analyticAt_fst
    · exact analyticAt_snd
  have cd:DifferentiableAt ℝ (onClock f t) ((B.C i).φ z):=(sc.differentiable (by decide) _).comp _ (d.differentiableAt.restrictScalars ℝ)
  have read:=true_flux ((B.C i).φa z m.1.1) cd (ag _ (here i z m)).differentiableAt
  exact congrArg (fun v:ℝ=>ENNReal.ofReal |v|) read.symm
end EAC.ResultI.Weighted15.Divisor16
end
