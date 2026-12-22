module
public import ECCountOriginalFastBank16
public import ECCountFastHeightBridge16
public import WeightedOriginalFourCurrents16
public import StrictPositiveMixedSource16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical ENNReal ContDiff
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
open AffineSlice
theorem original_unmasked_positive (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(wb:w.onBase)
    (η:(Fin k⊕Fin b)≃Fin n)(es:Set.range (leftPick η)=w.slow)(kp:0<k)(kn:k<n)
    (lo:AtLeast V (EAC.joint (selectRows (leftPick η)*w.U)) (k+1))(hi:¬AtLeast V (EAC.joint (selectRows (leftPick η)*w.U)) (k+2))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) (selectRows (leftPick η)*w.U) F)
    (pf:Prime F)(ker:∀T,relativeEval hq sf.1.1 (noneRows n) (selectRows (leftPick η)*w.U) T=0↔F∣T)
    (Q:LaurentOver (baseRing q (selectRows (leftPick η)*w.U)) b)
    (slow:Set.range w.P.row=extendRow (leftPick η) '' (↑L.eqn.coeff.support:Set (Row k)))
    (fast:Set.range w.Q.row=extendRow (rightPick η) '' (↑Q.coeff.support:Set (Row b)))
    (v:Fin 2→ℝ)(vb:v∈w.box)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v)):
    ∃r>0,∀s:ℝ,0<s→s≤r→positiveMass w v (selectRows (leftPick η)*w.U) (selectRows (rightPick η)*w.U) L.eqn Q s:=by
  classical
  letI:Nonempty (Fin w.P.m):=⟨w.i⟩
  letI:Nonempty (Fin w.Q.m):=⟨w.l⟩
  let e:=leftPick η;let g:=rightPick η;let A:=selectRows e*w.U;let C:=selectRows g*w.U
  obtain ⟨ai,sat,ab,wg,ord⟩:=original_frame_rows w η es
  have we(j):scaleWeights w (e j)=w.a:=by
    have mem:e j∈w.slow:=es ▸ Set.mem_range_self j
    simp [scaleWeights,mem]
  obtain ⟨x',xs,_⟩:=(show w.P.row w.i∈extendRow e '' (↑L.eqn.coeff.support:Set (Row k)) from slow ▸ Set.mem_range_self w.i)
  obtain ⟨y',ys,_⟩:=(show w.Q.row w.l∈extendRow g '' (↑Q.coeff.support:Set (Row b)) from fast ▸ Set.mem_range_self w.l)
  have sn:L.eqn.coeff.support.Nonempty:=⟨x',xs⟩;have fn:Q.coeff.support.Nonempty:=⟨y',ys⟩
  let hs:=principalHeight w w.P.row;let hf:=principalHeight w w.Q.row
  let f:=fixedMark w A (rawSlow A L.eqn);let G:=fun t z=>physicalCut A C Q (graph (restored w t z))
  have vi:=w.inside v vb
  obtain ⟨r₁,p₁,bank⟩:=source_mass_bank hq sf st w wb v vi code A C ai sat kp kn lo hi ord L pf ker Q fn ab
  obtain ⟨c,r₂,p₂,weak⟩:=original_four_currents hq sf st w wb v vi code e we A rfl ai ord sat kp kn lo hi L pf ker sn
  obtain ⟨r₃,p₃,op⟩:=Metric.mem_nhds_iff.mp (w.openO.mem_nhds vi)
  refine ⟨min r₁ (min r₂ (r₃/10)),by positivity,?_⟩
  intro s sp sr
  rw [le_min_iff,le_min_iff] at sr
  let T:=closedBall (planeCenter v) (s/2)
  let U:=ball (planeCenter v) (5*(3*s))
  have ib:closedBall (imagCenter v) (8*s)⊆w.O:=(closedBall_subset_ball (by linarith [sr.2.2]:8*s<r₃)).trans op
  have toO(p)(pm:p∈T):pairVec p∈w.O:=by
    apply ib;rw [mem_closedBall,←pairVec_center v];exact (pairVec_dist p (planeCenter v)).trans ((show dist p (planeCenter v)≤s/2 from pm).trans (by linarith))
  obtain ⟨B,_,⟨β,bp,geo⟩,mass⟩:=bank s sp sr.1
  obtain ⟨χ,cs,cc,nn,ub,cut,a,ap,fg⟩:=positive_mixed_source w vb sp ib c
  have heq:(fun p=>newtonMax L.eqn.coeff.support sn (selectedSignal w e 0 (pairVec p)))=hs:=funext (fun p=>printed_max w w.P.row e _ sn slow (pairVec p))
  have leT:T⊆closedBall (planeCenter v) s:=closedBall_subset_closedBall (by linarith)
  have wc(j:Fin 4)(φ:Plane→ℝ)(sm:ContDiff ℝ ∞ φ)(hc:HasCompactSupport φ)(su:tsupport φ⊆T):WeakRead B (fun Y=>Y^w.a) hs (steps c j) φ:=
    heq ▸ weak s sp sr.2.1 B j φ (sm.of_le (by decide)) hc (su.trans leT)
  have nq:0≤Real.log w.Q.m:=Real.log_nonneg (by exact_mod_cast (show 1≤w.Q.m from Nat.zero_lt_of_lt w.l.isLt))
  have gain:=select_gain hs hf χ c (T:=T) nq ap fg
  have track:=tracked_newton w w.Q.row g wg Q.coeff.support fn fast (isCompact_closedBall ..) toO
  have actual:=action_floor B c χ cs cc measurableSet_closedBall cut (fun Y:ℝ=>Y^w.a) (sourceHeight w C Q.coeff.support fn) hs hf bp
    ((geo.and (eventually_gt_atTop (0:ℝ))).mono fun Y y=>⟨pow_pos y.2 _,y.1⟩) track wc (show 0<a/(2*Real.pi) by positivity) gain
  obtain ⟨k₀,pk,lb⟩:=floor_tested w C Q.coeff.support fn B χ (mass χ (cs.of_le (by decide)) cc nn cut)
    (show 0<a/(2*Real.pi)/2 by positivity) actual
  refine ⟨χ,cs.of_le (by decide),cc,nn,ub,cut,k₀,pk,?_⟩
  apply Filter.Eventually.frequently
  filter_upwards [lb] with Y yes;rw [slow_plane_eq];exact yes
end EAC.ResultI.Weighted15.Divisor16
end
