module
public import ECCountOriginalMaskLoss16
public import ECCountSourcedCurrent16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
def positiveMass (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(C:Rows b n)
    (F:LaurentOver (baseRing q (noneRows n)) k)(G:LaurentOver (baseRing q A) b)(s:ℝ):Prop:=
  ∃χ:Plane→ℝ,ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧(∀x,0≤χ x) ∧(∀x,χ x≤1)∧
  tsupport χ⊆closedBall (planeCenter v) (s/2) ∧ ∃c:ℝ,0<c ∧ ∃ᶠY:ℝ in atTop,
   ENNReal.ofReal (c*(Y^w.a*Y^w.b))≤fullTestedMass (printedPlane w (noneRows n) A F (chartClock Y))
     (printedPlane w A C G (chartClock Y)) (fun x=>ENNReal.ofReal (χ x))
theorem split_test_region (F G:Plane→ℂ)(χ:Plane→ℝ)(ub:∀x,χ x≤1)(m:Plane→ℂ)(θ:ℝ){X:Set Plane}(sub:tsupport χ⊆X):
    fullTestedMass F G (fun x=>ENNReal.ofReal (χ x))≤
    fullTestedMass F G (fun x=>if ‖m x‖≤θ then ENNReal.ofReal (χ x) else 0)+
    fullRegionMass F G {x|x∈X ∧ θ≤‖m x‖}:=by
  let Z:Set Plane:={x|x∈X ∧ θ≤‖m x‖}
  let z:=fun x=>(fullMass F G x:ℝ≥0∞)
  unfold fullTestedMass fullRegionMass
  rw [tsum_subtype Z z,←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum;intro x
  by_cases sm:‖m x‖≤θ
  · simp only [if_pos sm];exact le_add_right le_rfl
  · simp only [if_neg sm,zero_mul,zero_add]
    by_cases xm:x∈tsupport χ
    · rw [indicator_of_mem (show x∈Z from ⟨sub xm,(lt_of_not_ge sm).le⟩)]
      have one:ENNReal.ofReal (χ x)≤1:=ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (ub x)
      simpa only [one_mul] using mul_le_mul_left one (z x)
    · simp [image_eq_zero_of_notMem_tsupport xm]
theorem unmasked_kept (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(wb:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(A:Rows k n)(C:Rows b n)
    (ai:Indep A)(sat:Sat A)(kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    (ord:RowBudget w A w.a){F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (pf:Prime F)(ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G)
    (Q:LaurentOver (baseRing q A) b)(ne:Q.coeff.support.Nonempty)(ab:Indep (Fin.append A C)):
    ∃r>0,∀s:ℝ,0<s→s≤r→positiveMass w v A C L.eqn Q s→keptPositive w v A C L.eqn Q s:=by
  obtain ⟨r,rp,loss⟩:=source_mask_loss hq sf st w wb v vi code A C ai sat kp kn lo hi ord L pf ker Q ne ab
  refine ⟨r,rp,?_⟩;intro s sp sr pos
  obtain ⟨χ,sc,hc,nn,ub,supp,c,cp,freq⟩:=pos
  refine ⟨c/2,by positivity,?_⟩;intro p pp
  obtain ⟨d,pay⟩:=loss s sp sr χ sc hc nn (supp.trans (closedBall_subset_closedBall (by linarith))) p pp (c/2) (by positivity)
  refine ⟨d,((freq.and_eventually pay).and_eventually (eventually_gt_atTop (0:ℝ))).mono ?_⟩
  rintro Y ⟨⟨lower,paid⟩,yp⟩
  let F₁:=printedPlane w (noneRows n) A L.eqn (chartClock Y)
  let G₁:=printedPlane w A C Q (chartClock Y)
  let H:=vectorRead (fixedMark w A p) Y
  let S:=Y^w.a*Y^w.b
  have sp':0<S:=by dsimp only [S];positivity
  have sub:tsupport χ⊆{x|pairVec x∈ball (imagCenter v) s}:=by
    intro x xm;exact (pairVec_center v ▸ pairVec_dist x (planeCenter v)).trans_lt
      ((show dist x (planeCenter v) ≤ s/2 from supp xm).trans_lt (by linarith))
  have maskcost:fullTestedMass F₁ G₁ (fun x=>if ‖H x‖≤exp (-(d*Y^w.a)) then ENNReal.ofReal (χ x) else 0)≤ENNReal.ofReal ((c/2)*S):=by
    dsimp only [F₁,G₁,H,S];rw [slow_plane_eq];exact paid
  apply ENNReal.le_of_add_le_add_left (a:=ENNReal.ofReal ((c/2)*S)) ENNReal.ofReal_ne_top
  calc
    _=ENNReal.ofReal (c*S):=by rw [←ENNReal.ofReal_add (by positivity) (by positivity)];congr 1;ring
    _≤_:=lower
    _≤_:=split_test_region F₁ G₁ χ ub H (exp (-(d*Y^w.a))) sub
    _≤_:=add_le_add maskcost le_rfl
end EAC.ResultI.Weighted15.Divisor16
end
