module
public import WeightedFirstChargeSplit16
public import WeightedOriginalShadowCost16
public import StrictFirstComplexCurrent16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Block16 Leaf16 Leaf16.First EACJensen16.OldGrowth EACJensen16.Raw16
variable {n k:ℕ}{V:Set (Point n)}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem region_read (c:ℂ)(f:Plane→ℂ)(W:Set Plane):
    pencilMass c f W=∫⁻z,fullRegionMass (pencilEq c z) f W:=by
  apply lintegral_congr;intro z;unfold fullTestedMass fullRegionMass
  rw [tsum_subtype W (fun p=>(fullMass (pencilEq c z) f p:ℝ≥0∞))]
  apply tsum_congr;intro p;by_cases pm:p∈W <;>simp [pm];rfl
theorem printed_counted (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(A:Rows k n)(ai:Indep A)(ord:RowBudget w A w.a)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)(pr:Prime F)
    (kernel:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G):
    ∃bad:Set ℂ,bad.Countable ∧∀c∉bad,∃r>0,∀R>0,R≤r→
    let f:=vectorRead (fixedMark w A (rawSlow A L.eqn));let W:=closedBall (planeCenter v) (R/3)
    (∃b≥0,∀ᶠY:ℝ in atTop,pencilMass c (f Y) W≤ENNReal.ofReal (b*Y^w.a))∧
    ∀M:Presentation n k,properDepth (q:=q) A M→∀u>0,∃γ:ℝ,∀ᶠY:ℝ in atTop,
      pencilMass c (f Y) (W∩{x|‖vectorRead (fixedMark w A M) Y x‖≤exp (-(γ*Y^w.a))})≤ENNReal.ofReal (u*Y^w.a):=by
  letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
  obtain ⟨t₀,tp,b₀,bc₀,read⟩:=original_first_complex_current hq sf w wb v vi code A ai ord
  obtain ⟨b₁,bc₁,charge⟩:=adjustable_first_bad_mass hq sf w wb A ai ord v vi code L pr kernel
  obtain ⟨t₁,p₁,prices⟩:=sparse_price sf w wb v vi A ord
  obtain ⟨t₂,p₂,sh⟩:=old_shadow (q:=q) sf w wb v vi A ord
  obtain ⟨t₃,p₃,an⟩:=shared_analytic sf w wb v vi
  obtain ⟨t₄,p₄,act⟩:=physical_slow_active hq sf w wb v vi A ai
  refine ⟨b₀∪b₁,bc₀.union bc₁,?_⟩;intro c good
  obtain ⟨t₅,p₅,cap,badMass⟩:=charge c (fun m=>good (Or.inr m))
  refine ⟨min t₀ (min t₁ (min t₂ (min t₃ (min (t₄/7) t₅)))),by positivity,?_⟩
  intro R rp le f W
  simp only [le_min_iff] at le
  let U:=ball (planeCenter v) (6*R)
  let gl:=fun Y:ℝ=>printedPlane w (noneRows n) A L.eqn (chartClock Y)
  have feq(Y):gl Y=f Y:=slow_plane_eq w A L.eqn _
  have inside:U⊆ball (planeCenter v) t₄:=ball_subset_ball (by have :=le.2.2.2.2.1;linarith)
  have wU:W⊆U:=closedBall_subset_ball (by linarith)
  have nr:=nonzero_generator L pr.ne_zero
  have non:L.eqn.coeff.support.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (fun eq=>nr (AddMonoidAlgebra.coeff_injective (by simpa using Finsupp.support_eq_empty.mp eq)))
  obtain ⟨price,Jp,rate⟩:=prices R rp le.2.1 c
  obtain ⟨realRead,resRead⟩:=read R rp le.1 c (fun m=>good (Or.inl m))
  have first:=realRead _ non
  have raw:=first_formats w A L.eqn ord
  obtain ⟨a,ha,largest⟩:=L.eqn.coeff.support.exists_max_image (fun a:Row k=>∑i,|a i|) non
  let C₀:ℕ:=(∑i,|a i|).toNat
  have wid(u)(hu:u∈L.eqn.coeff.support):(∑i,|u i|)*(((0:ℕ)+1:ℕ):ℤ)≤(C₀:ℤ)*1:=by
    simp only [Nat.zero_add,Nat.cast_one,mul_one];exact (largest _ hu).trans (Int.self_le_toNat _)
  have whole:=rate _ non _ raw.2.1 first (d:=0) (N:=1) (C:=C₀) (by decide) wid
  constructor
  · refine ⟨price*(C₀+1),by positivity,?_⟩;filter_upwards [whole] with Y run
    rw [←feq Y]
    have eq:=pencilMass_mono c (gl Y) (closedBall_subset_closedBall (x:=planeCenter v) (by linarith : R/3≤2*(R/3)))
    rw [region_read c (gl Y) (closedBall _ (2*(R/3)))] at eq
    exact eq.trans (by simpa only [Nat.cast_one,Nat.cast_zero,zero_add,mul_one,div_one] using run)
  intro M mp u up;let u':=u/2;have hp:0<u':=by dsimp [u'];positivity
  obtain ⟨C,d₀,choose⟩:=badMass M mp
  obtain ⟨d,hd,absorb⟩:=escape_degree Jp.le hp (C+1) cap d₀
  obtain ⟨N,np,P,pn,pw,h,hn,Q,qp,mass⟩:=choose d hd
  have ne:P.coeff.support.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (fun eq=>pn (AddMonoidAlgebra.coeff_injective (by simpa using Finsupp.support_eq_empty.mp eq)))
  have res:=rate _ ne _ (raw.2.2 P) (resRead _ ne) np (fun a i=>(pw a i).2)
  obtain ⟨η,ηp,num⟩:=absorb N np
  obtain ⟨m,shadow⟩:=sh R rp le.2.2.1 c L.eqn non (real_clock_error w v A R c _ non _ first) h hn u' hp
  have charged:=chartClock_tendsto.eventually (mass (R/3) (by positivity) (by have :=le.2.2.2.2.2;linarith) m)
  have rest:=chartClock_tendsto.eventually (an R rp le.2.2.2.1).2
  obtain ⟨Z,zr⟩:=raw.2.1
  refine ⟨Q,?_⟩;filter_upwards [shadow,charged,res,rest,act,eventually_gt_atTop (0:ℝ)] with Y shadow pay small reg active yp
  let t:=chartClock Y
  let E:=W∩{x|‖vectorRead (fixedMark w A M) Y x‖≤exp (-(Q*Y^w.a))}
  let χ:=enclosingTest v (R/3) (by positivity)
  have hol:AnalyticOnNhd ℂ (gl Y) U:=by intro p pu;rw [show gl Y=flatRead (jointPhysical w) (bothRows A) Z t from (zr _).symm];exact flat_hol w _ _ _ _ (reg.1 p pu)
  have active':∀p∈U,¬gl Y=ᶠ[𝓝 p]0:=fun p pu=>feq Y ▸ active p (inside pu) L.eqn nr
  have ph:(fun p:Plane=>atom w c (vecClock (t,p)) h 0)=oldFlat w h t:=by funext p;rw [atom,line_zero];rfl
  have bound:=integrated_split w A L.eqn M h v (R/3) Q c t m isOpen_ball (fun _ p=>wU p.1) (fun _ p=>p.1) χ χ.continuous.measurable
    (fun p (pm:p∈E)=>le_of_eq (χ.one_of_mem_closedBall (closedBall_subset_closedBall (by change R/3≤2*(R/3);linarith) pm.1)).symm)
    (by rw [χ.tsupport_eq];apply closedBall_subset_ball;change 3*(R/3)<6*R;linarith) hol active' (ph ▸ (reg.2 h).continuousOn)
    (fun p (pm:p∈E)=>by rw [show lineScale w.a t=Y^w.a from chartScale _ yp,neg_mul];exact pm.2)
  have bad:=absorb_charge np (pow_nonneg yp.le w.a) num (pay volume)
    (small.trans (ENNReal.ofReal_le_ofReal (by push_cast;gcongr <;>linarith)))
  rw [←feq Y];refine bound.trans ((add_le_add bad shadow).trans ?_)
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)];apply ENNReal.ofReal_le_ofReal;dsimp [u'];ring_nf;exact le_rfl
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
