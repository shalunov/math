module
public import ECCountUnmaskedKept16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
def massBankData (w:WeightedContact V)(C:Rows b n)(S:Finset (Row b))(ne:S.Nonempty)(f g:ℂ→Vec 2→ℂ)(U T:Set Plane):Prop:=
    ∃bank:∀Y:ℝ,PatchBank (vectorRead f Y) (regularCurve (vectorRead f Y) U),
    (∀Y i,∀x∈(bank Y).P i,∃j:Bool,((bank Y).C i).τ=coordL j) ∧
    (∃β≥0,∀ᶠY:ℝ in atTop,(bank Y).area T≤ENNReal.ofReal (β*Y^w.a)∧ContinuousOn (sourceHeight w C S ne Y) T) ∧
    ∀χ:Plane→ℝ,ContDiff ℝ 2 χ→HasCompactSupport χ→(∀x,0≤χ x)→tsupport χ⊆T→ originalMassLimit w C S ne f g U bank χ
theorem source_mass_bank (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(wb:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(A:Rows k n)(C:Rows b n)
    (ai:Indep A)(sat:Sat A)(kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    (ord:RowBudget w A w.a){F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (pf:Prime F)(ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G)
    (Q:LaurentOver (baseRing q A) b)(ne:Q.coeff.support.Nonempty)(ab:Indep (Fin.append A C)):
    let f:=fixedMark w A (rawSlow A L.eqn);let g:=fun t z=>physicalCut A C Q (graph (restored w t z))
    ∃r:ℝ,0<r ∧∀s:ℝ,0<s→s≤r→massBankData w C Q.coeff.support ne f g (ball (planeCenter v) (5*(3*s))) (closedBall (planeCenter v) (s/2)):=by
  intro f g
  obtain ⟨u,up,old⟩:=AffineSlice.original_firstControl hq sf w wb v vi code A ai ord L pf ker
  obtain ⟨z,zp,run⟩:=original_second_limit hq sf st w wb v vi A C ai sat kp kn lo hi L pf ker ord code
  obtain ⟨h,hp,hol⟩:=source_collar w v vi
  obtain ⟨leaf,_,jets,_⟩:=common_jet_charge_leaf hq sf st A ai sat kp kn lo hi (Fin.append A C) ab
    (fun j=>Fin.append_left A C j) (J:=Empty) (fun j=>j.elim) (fun j=>j.elim)
  have zz:(fun j:Fin b=>rowSlot q A (Fin.append A C (Fin.natAdd k j)))=(fun j=>rowSlot q A (C j)):=funext (fun j=>congrArg (rowSlot q A) (Fin.append_right A C j))
  obtain ⟨p,pp,lim⟩:=(run leaf (fun P pn W=>zz ▸ jets P pn W)).1 Q ne
  refine ⟨min h (min u (z/3)),by positivity,?_⟩;intro s sp sr
  rw [le_min_iff,le_min_iff] at sr
  obtain ⟨B,cb,⟨β,bp,area⟩,depth⟩:=old s sp sr.2.1
  unfold massBankData
  refine ⟨B,cb,⟨β,bp,?_⟩,?_⟩
  · filter_upwards [area,hol] with Y ar hy
    refine ⟨(measure_mono (closedBall_subset_closedBall (by linarith :s/2≤4*(3*s)))).trans ar,?_⟩
    intro x hx
    exact ((source_holomorphic (q:=q) (k:=k) w Y x hy.1 (hy.2 x (closedBall_subset_ball (by linarith [sr.1]:s/2<h) hx))).2.1 C _ ne).continuousWithinAt
  · intro χ sc hc nn cut
    exact lim (3*s) (by positivity) (by linarith [sr.2.2]) B cb ⟨β,bp,area⟩ (depth p pp) χ sc hc nn (cut.trans (closedBall_subset_closedBall (by linarith)))
end EAC.ResultI.Weighted15.Divisor16
end
