module
public import StrictOriginalPitchMass16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
open Set Filter Topology Algebra MvPolynomial Metric Real Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread StrictCone StrictCone.Freeze15 EACJensen16.Raw16 EACJensen16.OldGrowth Divisor16 Phase15
variable {K:Type}[Field K][Algebra ℂ K]{n k m b:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem printed_hol (w:WeightedContact V)(A:Rows k n)(C:Rows m n)(f:LaurentOver (baseRing q A) m)(t:ℂ)
    (p:PhysPlane)(tn:t≠0)(hl:AnalyticAt ℂ w.s (t,pairVec p)):AnalyticAt ℂ (printedPlane w A C f t) p:=by
  obtain ⟨l,H,F,G,eq⟩:=pair_pitch (C:=C) (q:=q) (0:LaurentOver (baseRing q (noneRows n)) k) f
  let ps:=pitchSlots H (0:Vec n)
  have read:fiberValue (jointPhysical w) H (Fin.castAdd l) (Fin.natAdd l) ps t G=printedPlane w A C f t:=by
    funext h;have rd:=(eq (jointPhysical w) 0 (vecClock (t,h))).2
    simpa [fiberValue,printedPlane,jointPhysical,unpack,clock_cons,ps] using rd
  rw [←read]
  apply fiberValue_analytic
  apply joint_hol
  · exact tn
  · simpa [unpack,clock_cons] using hl
theorem slow_plane_eq (w:WeightedContact V)(A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k)(t:ℂ):
    printedPlane w (noneRows n) A f t = fixedMark w A (rawSlow A f) t∘pairVec:=by
  funext h;exact (rawSlow_read A f _ t).symm
variable {w:WeightedContact V}{A:Rows k n}{t:ℂ}{x:Vec 2}{j:Fin 2}{T:ℝ}
def GraphDisc.full_source {f:LaurentOver (baseRing q (noneRows n)) k}
    (M:GraphDisc w A q t x j T (fixedMark w A (rawSlow A f) t))(C:Rows m n)(g:LaurentOver (baseRing q A) m)
    (tn:t≠0)(tp:0<T)(hl:AnalyticAt ℂ w.s (t,x)):
    FullSmoothAt (printedPlane w (noneRows n) A f t) (printedPlane w A C g t) (toPhys x):=by
  let F:=printedPlane w (noneRows n) A f t;let G:=printedPlane w A C g t
  have zero:0∈ball (0:ℂ) (1/(16*T^3)):=mem_ball_self (by positivity)
  obtain ⟨free,old,fa,ga,fix⟩:=M.analytic_chart zero
  have ctr:M.plane 0=toPhys x:=congrArg toPhys M.origin
  have key:M.free (toPhys x)=0:=ctr ▸ free
  let sg:=slow_plane_eq w A f t
  have af:AnalyticAt ℂ F (toPhys x):=printed_hol w _ _ _ _ _ tn (by simpa using hl)
  have ag:AnalyticAt ℂ G (toPhys x):=printed_hol w _ _ _ _ _ tn (by simpa using hl)
  refine ⟨M.plane,M.free,ctr ▸ fa,?_,?_,?_,af,?_⟩
  · rwa [key]
  · rw [←ctr,sg];exact fix
  · rw [←ctr,sg];exact old
  · rw [key];exact ag.comp_of_eq ga ctr
end EAC.ResultI.Weighted15.Block16
end
