module
public import WeightedFirstWidth16
public import StrictFirstEngine16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab StrictCone StrictCone.Freeze15 Leaf16 Leaf16.First Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {n k:ℕ}{V:Set (Point n)}
theorem coord_pencils (e:Frame){U:Set Plane}(mu:MeasurableSet U):
    ∃B:PencilBank e U,∀u i,∀q∈(B u).P i,∃j:Bool,((B u).C i).τ=coordL j:=by
  choose B good using fun u:ℂ=>coordinate_patch_bank (F:=equation e u) (measured_regular mu) (fun _ m=>m.2.1) (fun _ m=>m.2.2)
  exact ⟨B,good⟩
theorem chartScale (a:ℕ){Y:ℝ}(yp:0<Y):lineScale a (chartClock Y)=Y^a:=by simp [lineScale,chartClock_spec yp]
theorem sparse_price (sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (A:Rows k n)(ord:RowBudget w A w.a):
    ∃r>0,∀R>0,R≤r→∀c:ℂ,∃J>0,∀(S:Finset (Row k))(ne:S.Nonempty)(G:ℂ→Plane→ℂ),
      (∃Z:MvPolynomial (RawVars 3 n (k+k)) ℂ,∀t,flatRead (jointPhysical w) (bothRows A) Z t=G t)→
      FirstError w v A R c S ne G→∀{d N C:ℕ},0<N→(∀u∈S,(∑i,|u i|)*((d+1:ℕ):ℤ)≤(C:ℤ)*N)→
      ∀ᶠY:ℝ in atTop,(∫⁻z,fullRegionMass (pencilEq c z) (G (chartClock Y)) (closedBall (planeCenter v) (2*(R/3))))≤
        ENNReal.ofReal (J*(C+1)*N/(d+1)*Y^w.a):=by
  obtain ⟨r₁,r₁p,j,jp,height⟩:=slow_width w v vi A ord
  obtain ⟨r₂,r₂p,analytic⟩:=shared_analytic sf w wb v vi
  refine ⟨min (r₁/2) r₂,lt_min (by positivity) r₂p,?_⟩;intro R rp rle c
  let U:=ball (planeCenter v) (6*R);let T:=closedBall (planeCenter v) R
  obtain ⟨B,cb⟩:=coord_pencils (shear c) (U:=U) measurableSet_ball
  have up:0<R/3:=by positivity
  let χ:=enclosingTest v (R/3) up
  have sc:ContDiff ℝ 2 (χ:Plane→ℝ):=χ.contDiff
  have st:tsupport (χ:Plane→ℝ)⊆T:=by rw [χ.tsupport_eq];apply closedBall_subset_closedBall;change 3*(R/3)≤R;linarith
  have su:T⊆U:=closedBall_subset_ball (by linarith)
  obtain ⟨J,Jp,price⟩:=pencil_price (shear c) isOpen_ball (isCompact_closedBall ..) B sc χ.hasCompactSupport (fun _=>χ.nonneg) (st.trans su) st
  refine ⟨J*j,mul_pos Jp jp,?_⟩;intro S ne G raw err d N C np width
  let b:=j*(C+1)*N/(d+1);have bp:0<b:=by dsimp [b];positivity
  obtain ⟨Z,zr⟩:=raw
  have hol:=chartClock_tendsto.eventually (analytic R rp (rle.trans (min_le_right ..))).2
  have arg(q:Plane)(hq:q∈T):q∈ball (planeCenter v) r₁:=closedBall_subset_ball (by have :=rle.trans (min_le_left ..);linarith) hq
  let G':=fun Y:ℝ=>G (chartClock Y)
  let H:=fun Y:ℝ=>fun q=>unscaledHeight w A S ne (chartClock Y) q/Y^w.a
  have live:∀ᶠY:ℝ in atTop,0<Y^w.a∧AnalyticOnNhd ℂ (G' Y) U∧∀p∈U∩T,|H Y p|≤b:=by
    filter_upwards [hol,height,eventually_gt_atTop (0:ℝ)] with Y an bd yp
    refine ⟨pow_pos yp _,fun p pm=>?_,fun p pm=>?_⟩
    · rw [show G' Y=flatRead (jointPhysical w) (bothRows A) Z (chartClock Y) from (zr _).symm]
      exact flat_hol w _ _ _ _ (an.1 p pm)
    · exact (bd S ne width p (arg p pm.2)).trans (by dsimp [b];gcongr <;>linarith)
  have cost:=price G' (fun Y:ℝ=>Y^w.a) H bp live (fun u pu=>by
    filter_upwards [chartClock_tendsto.eventually (err B cb χ sc χ.hasCompactSupport (fun _=>χ.nonneg) st u pu),eventually_gt_atTop (0:ℝ)] with Y paid yp
    simpa only [chartScale w.a yp,G',H] using paid)
  refine cost.mono fun Y cy=>?_ 
  have cap(p:Plane)(pm:p∈closedBall (planeCenter v) (2*(R/3))):1≤χ p:=le_of_eq (χ.one_of_mem_closedBall pm).symm
  have incl(z:ℂ):fullRegionMass (pencilEq c z) (G' Y) (closedBall (planeCenter v) (2*(R/3)))≤
       fullTestedMass (equation (shear c) z) (G' Y) (fun p=>ENNReal.ofReal (χ p)):=region_le_tested cap
  exact (lintegral_mono incl).trans (cy.trans_eq (by congr 1;dsimp [b];ring))
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
