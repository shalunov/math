module
public import ECCountPhysicalMaskJets16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology Metric MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Block16 EACJensen16.OldGrowth
variable {n k b h j:ℕ}{V:Set (Point n)}
theorem off_mask_flux (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(H:Rows h n)(N:Rows j n)
    (order:RowBudget w (jointRows H N) w.b)(A:Rows k n)(ao:RowBudget w A w.a):
    ∃R₀>0,∀R:ℝ,0<R→R≤R₀→∀(f g:ℂ→Vec 2→ℂ),FlatWritten w H f→FlatWritten w (jointRows H N) g→
    ∀(C:Rows b n)(S:Finset (Row b))(ne:S.Nonempty)(m p:Presentation n k){rf:ℝ},R<rf→
    isolatedOnDeficit w v A C S ne m f g rf→
    ∀{U:Set Plane}(B:∀Y:ℝ,PatchBank (vectorRead f Y) (regularCurve (vectorRead f Y) U)),
    IsOpen U→closedBall (planeCenter v) (4*R)⊆U→U⊆ball (planeCenter v) (5*R)→
    (∀ᶠY:ℝ in atTop,AnalyticOnNhd ℂ (vectorRead f Y) U∧AnalyticOnNhd ℂ (vectorRead g Y) U∧
      (∀q∈U,vectorRead f Y q=0→¬vectorRead f Y=ᶠ[𝓝 q]0) ∧(∀i,∀x∈(B Y).P i,∃j:Bool,((B Y).C i).τ=coordL j))→
    (∃c:ℝ,0≤c∧∀ᶠY:ℝ in atTop,(B Y).area (closedBall (planeCenter v) (4*R))≤ENNReal.ofReal (c*Y^w.a))→
    ∀(χ:Plane→ℝ),ContDiff ℝ 2 χ→HasCompactSupport χ→(∀x,0≤χ x)→tsupport χ⊆closedBall (planeCenter v) R→
    ∀L:ℝ,(∀ᶠY:ℝ in atTop,∀x∈tsupport χ, -L≤sourceHeight w C S ne Y x)→∀γ:ℝ,0<γ→∀u:ℝ,0<u→
    ∀ᶠY:ℝ in atTop,let c:=γ/Y^w.a;let a:=-(L+2)*Y^w.b;let mask:=vectorRead (fixedMark w A (p*m)) Y
    (B Y).darg (DepthCut.badCut χ c mask) (vectorRead g Y)
      (deep a (vectorRead g Y) χ\depthRegion U mask (exp (-5/c)))≤ENNReal.ofReal (u*(Y^w.a*Y^w.b)):=by
  obtain ⟨r,rp,flux⟩:=moving_test_loss w v vi code H N order
  obtain ⟨z,zp,marks⟩:=plane_marks w v vi A ao
  let r0:=min r (z/6)
  refine ⟨r0,lt_min rp (by positivity),?_⟩;intro R pr le f g hf hg C S ne m p rf fst isolated U B op sub ub geo area χ sc hc nn su L low γ gp
  have rz:5*R<z:=by have hh:=le.trans (min_le_right r (z/6));linarith
  have zz:R<z:=by linarith
  have wz:U⊆ball (planeCenter v) z:=ub.trans (ball_subset_ball rz.le)
  let T:=closedBall (planeCenter v) R
  have tu:T⊆U:=(closedBall_subset_closedBall (by linarith:R≤4*R)).trans sub
  let pY:=vectorRead (fixedMark w A (p*m));let c:=fun Y:ℝ=>γ/Y^w.a
  let cut:=fun Y=>DepthCut.badCut χ (c Y) (pY Y)
  let E:=fun Y:ℝ=>deep (-(L+2)*Y^w.b) (vectorRead g Y) χ\depthRegion U (pY Y) (exp (-5/c Y))
  obtain ⟨b,bp,mu⟩:=marks (p*m)
  obtain ⟨j₁,H₁,jp,bound⟩:=moving_jet_cost sc hc zp zz bp mu γ gp
  obtain ⟨b',bp',old⟩:=marks p
  obtain ⟨δ,dp,isol⟩:=isolated 1 (by norm_num)
  have ratio(Y:ℝ)(y0:0<Y): (-5/c Y)= -(5/γ*Y^w.a):=by dsimp [c];field_simp [gp.ne',(pow_pos y0 w.a).ne']
  apply flux R pr (le.trans (min_le_left ..)) f g hf hg B op sub geo area E cut
  · refine ⟨j₁,H₁,jp,?_⟩
    filter_upwards [mu,bound,eventually_gt_atTop (0:ℝ)] with Y hr bd yy
    have af:AnalyticOnNhd ℂ (pY Y) U:=fun x hx=>(hr x (wz hx)).1
    refine ⟨(DepthCut.bad_cutoff sc hc nn (su.trans tu) af (div_pos gp (pow_pos yy _))).1,?_⟩
    intro x hx
    apply bd x (su hx.1.1.1)
    have no:=hx.1.2;rw [ratio Y yy] at no
    by_contra! small
    exact no ⟨hx.2.1,small.le⟩
  · refine ⟨δ,dp,?_⟩
    filter_upwards [mu,old,geo,isol (5/γ+b'),low,eventually_gt_atTop (1:ℝ)] with Y marks marks' hA ir lo big
    have yy:=zero_lt_one.trans big
    have an:AnalyticOnNhd ℂ (pY Y) U:=fun x hx=>(marks x (wz hx)).1
    have em:=deep_measurable op hA.2.1.continuousOn (su.trans tu) (-(L+2)*Y^w.b)
    have pm:=depthRegion_meas op an.continuousOn (exp (-5/c Y))
    refine ⟨em.diff pm,fun x hx=>su hx.1.1,?_⟩
    intro x hit
    have xs:=hit.1.1.1;have xt:=su xs
    have d: x∈deficitSet (tsupport χ) (vectorRead g Y) (sourceHeight w C S ne Y) (Y^w.b) 1:=
      (deficit_payment_fields Subset.rfl lo (one_le_pow₀ big.le) le_rfl).1 hit.1.1
    apply ir (tsupport χ) U (su.trans (closedBall_subset_ball fst)) x ⟨d,hit.2⟩
    apply outside_product w A p m (h:=b') (d:=5/γ) (marks' x (wz (tu xt))).2
    have hh:=hit.1.2;rw [ratio Y yy] at hh
    exact lt_of_not_ge (fun no=>hh ⟨tu xt,no⟩)
end EAC.ResultI.Weighted15.Divisor16
end
