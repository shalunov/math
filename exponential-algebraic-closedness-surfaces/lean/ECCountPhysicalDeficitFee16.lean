module
public import ECCountLocalPhysicalTail16
public import ECCountOriginalDeficitSets16
public import ECCountOriginalSignedRows16
@[expose] public section
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
open Set Filter Topology Metric MeasureTheory MvPolynomial Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP Count.HP.Path.Relative Count.HP.Path.Relative.Slab Block16 EACJensen16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {n k b a h m:ℕ}{V:Set (Point n)}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}
def FlatWritten (w:WeightedContact V)(H:Rows h n)(g:ℂ→Vec 2→ℂ):Prop:=
  ∃Q:MvPolynomial (RawVars 3 n h) ℂ,∀t z,flatRead (jointPhysical w) H Q t z=g t (pairVec z)
def depthNoncapture (w:WeightedContact V)(A:Rows k n)(p:Presentation n k){f:ℝ→Plane→ℂ}
    (U W:Set Plane)(B:∀Y,PatchBank (f Y) (regularCurve (f Y) U)):Prop:=
  ∀u:ℝ,0<u→∃γ:ℝ,∀ᶠY:ℝ in atTop,(B Y).area (W∩depthRegion U (vectorRead (fixedMark w A p) Y) (exp (-(γ*Y^w.a))))≤ENNReal.ofReal (u*Y^w.a)
def deficitFee (w:WeightedContact V)(C:Rows b n)(S:Finset (Row b))(ne:S.Nonempty)(f g:ℂ→Vec 2→ℂ)
    (U T:Set Plane)(B:∀Y,PatchBank (vectorRead f Y) (regularCurve (vectorRead f Y) U))(χ:Plane→ℝ):Prop:=
  ∀ε>0,∀u:ℝ,0<u→∀ᶠY:ℝ in atTop,
    let E:=deficitSet T (vectorRead g Y) (sourceHeight w C S ne Y) (Y^w.b) ε
    (B Y).area E≤ENNReal.ofReal (u*Y^w.a)∧(B Y).darg χ (vectorRead g Y) E≤ENNReal.ofReal (u*(Y^w.a*Y^w.b))
theorem isolated_deficit_fee (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(H:Rows h n)(N:Rows m n)
    (old:RowBudget w H w.a)(new:RowBudget w (jointRows H N) w.b):
    ∃R₀>0,∀R:ℝ,0<R→R≤R₀→∀(A:Rows k n)(C:Rows b n)(S:Finset (Row b))(ne:S.Nonempty)(p:Presentation n k)
    (f g:ℂ→Vec 2→ℂ),FlatWritten w H f→FlatWritten w H (fixedMark w A p)→FlatWritten w (jointRows H N) g→
    ∀{rf:ℝ},R<rf→isolatedOnDeficit w v A C S ne p f g rf→
    ∀(U T:Set Plane)(B:∀Y,PatchBank (vectorRead f Y) (regularCurve (vectorRead f Y) U))(χ:Plane→ℝ),
    ContDiff ℝ 2 χ→HasCompactSupport χ→MeasurableSet T→T⊆closedBall (planeCenter v) R→IsOpen U→
    let W:=closedBall (planeCenter v) (4*R)
    W⊆U→(∀ᶠY:ℝ in atTop,AnalyticOnNhd ℂ (vectorRead f Y) U∧AnalyticOnNhd ℂ (vectorRead (fixedMark w A p) Y) U∧
      AnalyticOnNhd ℂ (vectorRead g Y) U∧(∀z∈U,vectorRead f Y z=0→¬vectorRead f Y=ᶠ[𝓝 z]0)∧
      (∀i,∀x∈(B Y).P i,∃j:Bool,((B Y).C i).τ=coordL j)∧ContinuousOn (sourceHeight w C S ne Y) T)→
    (∃c:ℝ,0≤c∧∀ᶠY:ℝ in atTop,(B Y).area W≤ENNReal.ofReal (c*Y^w.a))→
    depthNoncapture w A p U W B→deficitFee w C S ne f g U T B χ:=by
  obtain ⟨R₀,rp,pay⟩:=local_physical_tail w v vi code H N w.a w.b old new
  refine ⟨R₀,rp,?_⟩;intro R pos le A C S ne p f g ef ep eg rf less isol U T B χ sc hc mt sub op W wsub hol tot deep
  obtain ⟨F,fr⟩:=ef;obtain ⟨P,pr⟩:=ep;obtain ⟨G,gr⟩:=eg
  let X:=fun Y:ℝ=>Y^w.a
  let D:=fun Y:ℝ=>Y^w.b
  let h:=fun γ Y:ℝ=>exp (-(γ*X Y))
  intro ε eps
  let E:=fun Y:ℝ=>deficitSet T (vectorRead g Y) (sourceHeight w C S ne Y) (D Y) ε
  have arg:=pay R pos le F P G sc hc (l:=atTop) chartClock X D X (fun _=>U) E h
  have eqf:flatRead (jointPhysical w) H F=fun t z=>f t (pairVec z):=funext fun t=>funext (fr t)
  have eqp:flatRead (jointPhysical w) H P=fun t z=>fixedMark w A p t (pairVec z):=funext fun t=>funext (pr t)
  have eqg:flatRead (jointPhysical w) (Fin.append H N) G=fun t z=>g t (pairVec z):=funext fun t=>funext (gr t)
  dsimp only at arg
  rw [eqf,eqp,eqg] at arg
  obtain ⟨_,sep,xt,dt⟩:=previous_pitch_separation (X:=fun Y:ℝ=>Y) tendsto_id w.pos w.gap
  have tu:T⊆U:=sub.trans ((closedBall_subset_closedBall (by linarith: R≤4*R)).trans wsub)
  refine arg B chartClock_tendsto xt dt sep ?_ ?_ tot deep ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with Y yp
    simp [X,D,chartClock_spec yp,pow_pos yp]
  · filter_upwards [hol] with Y rec
    obtain ⟨hf,hp,hg,live,coordinates,ch⟩:=rec
    refine ⟨op,wsub,hf,hp,hg,live,coordinates,deficitSet_measurable mt (hg.continuousOn.mono tu) ch _ _,?_⟩
    exact fun x e=>sub e.1
  · obtain ⟨δ,dp,run⟩:=isol ε eps
    refine ⟨δ,dp,?_⟩;intro γ
    filter_upwards [run γ] with Y select
    exact ⟨(exp_pos _).le,select T U (sub.trans (closedBall_subset_ball less))⟩
end EAC.ResultI.Weighted15.Divisor16
end
