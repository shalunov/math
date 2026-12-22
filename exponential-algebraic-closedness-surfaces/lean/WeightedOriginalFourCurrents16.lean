module
public import WeightedPhysicalFourPositive16
public import WeightedSignedProjectionLimit16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Block16 Leaf16 Leaf16.First EACJensen16.OldGrowth EACJensen16.Raw16
variable {n k:ℕ}{V:Set (Point n)}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem original_four_currents (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(wb:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(e:Fin k↪Fin n)(wt:∀i,scaleWeights w (e i)=w.a)
    (A:Rows k n)(eqA:selectRows e*w.U=A)(ai:Indep A)(ord:RowBudget w A w.a)
    (sat:Sat A)(kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)(pr:Prime F)
    (kernel:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G)(ne:L.eqn.coeff.support.Nonempty):
    let f:=vectorRead (fixedMark w A (rawSlow A L.eqn));let H:=fun p:Plane=>newtonMax L.eqn.coeff.support ne (selectedSignal w e 0 (pairVec p))
    ∃c:ℂ,∃r>0,∀s>0,s≤r→
    let U:=ball (planeCenter v) (5*(3*s))
    ∀B:(Y:ℝ)→PatchBank (f Y) (regularCurve (f Y) U),∀j:Fin 4,
      ∀χ:Plane→ℝ,ContDiff ℝ 2 χ→HasCompactSupport χ→tsupport χ⊆closedBall (planeCenter v) s→WeakRead B (fun Y=>Y^w.a) H (steps c j) χ:=by
  intro f H
  obtain ⟨c,r,rp,physical⟩:=four_positive hq sf st w wb v vi code e wt A eqA ai ord sat kp kn lo hi L pr kernel ne
  refine ⟨c,r,rp,?_⟩;intro s sp sr U B j χ sc hc su
  obtain ⟨ch,all⟩:=physical s sp sr
  exact signed_from_positive B (fun Y=>Y^w.a) H (steps c j) v sp isOpen_ball (closedBall_subset_ball (by linarith:3*s<5*(3*s))) ch (all B j) sc hc su
#print axioms original_four_currents
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
