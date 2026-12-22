module
public import WeightedOriginalPencilControl16
@[expose] public section
noncomputable section
set_option maxHeartbeats 850000
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Block16 Leaf16 Leaf16.First EACJensen16.OldGrowth EACJensen16.Raw16
variable {n k:ℕ}{V:Set (Point n)}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem original_firstControl (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(A:Rows k n)(ai:Indep A)(ord:RowBudget w A w.a)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)(pr:Prime F)
    (kernel:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G):
    ∃r>0,∀s>0,s≤r→firstControl (q:=q) w A (fixedMark w A (rawSlow A L.eqn)) v s:=by
  obtain ⟨bad,ct,all⟩:=printed_counted hq sf w wb v vi code A ai ord L pr kernel
  obtain ⟨c,c₀,c₁,_⟩:=four_good ct
  obtain ⟨r₀,p₀,a₀⟩:=all c c₀
  obtain ⟨r₁,p₁,a₁⟩:=all (c+1) c₁
  obtain ⟨r₂,p₂,active⟩:=physical_slow_active hq sf w wb v vi A ai
  obtain ⟨r₃,p₃,curve⟩:=source_collar w v vi
  refine ⟨min (min r₀ r₁/36) (min r₂ r₃/16),by positivity,?_⟩;intro s sp sr
  let U:=ball (planeCenter v) (5*(3*s));let W:=closedBall (planeCenter v) (4*(3*s))
  let f:=vectorRead (fixedMark w A (rawSlow A L.eqn))
  have R:36*s≤min r₀ r₁:=by have:=sr.trans (min_le_left ..);linarith
  have small:5*(3*s)≤min r₂ r₃:=by have:=sr.trans (min_le_right ..);linarith
  have one:=a₀ (36*s) (by positivity) (R.trans (min_le_left ..))
  have two:=a₁ (36*s) (by positivity) (R.trans (min_le_right ..))
  dsimp only at one two
  rw [show 36*s/3=4*(3*s) from by ring] at one two
  have both(d:ℂ)(dm:d∈({c,c+1}:Set ℂ)):
      (∃b≥0,∀ᶠY:ℝ in atTop,pencilMass d (f Y) W≤ENNReal.ofReal (b*Y^w.a))∧
      ∀M:Presentation n k,properDepth (q:=q) A M→∀u>0,∃γ:ℝ,∀ᶠY:ℝ in atTop,
        pencilMass d (f Y) (W∩{x|‖vectorRead (fixedMark w A M) Y x‖≤exp (-(γ*Y^w.a))})≤ENNReal.ofReal (u*Y^w.a):=by
    rcases (show d=c∨d=c+1 from by simpa using dm) with rfl|rfl;exact one;exact two
  apply control_from_pencils w A _ v sp c
  · filter_upwards [curve,active] with Y hol ac
    refine ⟨fun p pm=>((source_holomorphic (q:=q) (k:=k) (b:=0) w Y p hol.1 (hol.2 p ((ball_subset_ball (small.trans (min_le_right ..))) pm))).1 A (rawSlow A L.eqn)),?_⟩
    intro p pm;exact ac _ (ball_subset_ball (small.trans (min_le_left ..)) pm) L.eqn (nonzero_generator L pr.ne_zero)
  · exact fun d dm=>(both d dm).1
  · intro M _;filter_upwards [curve] with Y hc
    intro p pu;exact ((source_holomorphic (q:=q) (k:=k) (b:=0) w Y p hc.1 (hc.2 p (ball_subset_ball (small.trans (min_le_right ..)) pu))).1 A M).continuousAt.continuousWithinAt
  · intro M mp d dm u up;obtain ⟨γ,pay⟩:=(both d dm).2 M mp u up
    refine ⟨γ,pay.mono (fun Y p=>?_)⟩
    exact (pencilMass_mono d (f Y) (S:=W∩depthRegion U _ _) (T:=W∩{x|‖vectorRead (fixedMark w A M) Y x‖≤exp (-(γ*Y^w.a))}) (fun _ h=>⟨h.1,h.2.2⟩)).trans p
#print axioms original_firstControl
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
