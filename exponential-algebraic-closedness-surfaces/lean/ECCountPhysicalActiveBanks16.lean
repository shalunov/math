module
public import ECCountTrueSlowGerm16
public import WeightedTrueCoordinateBank16
@[expose] public section
noncomputable section
set_option maxHeartbeats 950000
open Set Filter Topology Metric Real MeasureTheory TopologicalSpace
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem chart_measured {f:Plane→ℂ}(B:CurvePatch f):MeasurableSet {y|y∈B.O∧f y=0}:=by
  let φ:=B.O.piecewise (fun y=>B.φ (B.τ y)) id
  have cont:ContinuousOn (fun y=>B.φ (B.τ y)) B.O:=B.φa.continuousOn.comp B.τa.continuousOn B.lands
  have meas:Measurable φ:=cont.measurable_piecewise continuous_id.continuousOn B.oo.measurableSet
  have eq:{y|y∈B.O∧f y=0}=B.O∩{y|φ y=y}:=by
    ext y
    constructor
    · rintro ⟨mem,zero⟩;exact ⟨mem,(piecewise_eq_of_mem _ _ _ mem).trans (B.back y mem zero)⟩
    · rintro ⟨mem,eq⟩;refine ⟨mem,?_⟩
      change φ y=y at eq
      have val:B.φ (B.τ y)=y:=(piecewise_eq_of_mem _ _ _ mem).symm.trans eq
      exact val ▸ (B.reads _ (B.lands mem)).1
  rw [eq];exact B.oo.measurableSet.inter (measurableSet_eq_fun meas measurable_id)
theorem measured_regular {f:Plane→ℂ}{U:Set Plane}(mu:MeasurableSet U):MeasurableSet (regularCurve f U):=by
  obtain ⟨T,count,cov⟩:=isOpen_iUnion_countable (fun B:CurvePatch f=>B.O) (fun B=>B.oo)
  have eq:regularCurve f U=U∩⋃B∈T,{y|y∈B.O∧f y=0}:=by
    ext x;constructor
    · rintro ⟨xu,zero,smooth⟩
      obtain ⟨B,hb⟩:=make_patch smooth
      have mem:x∈⋃B:CurvePatch f,B.O:=mem_iUnion.mpr ⟨B,hb⟩
      rw [←cov] at mem
      obtain ⟨C,mc,hc⟩:=mem_iUnion₂.mp mem
      exact ⟨xu,mem_iUnion₂.mpr ⟨C,mc,hc,zero⟩⟩
    · rintro ⟨xu,cover⟩
      obtain ⟨C,_,hc,zero⟩:=mem_iUnion₂.mp cover
      exact ⟨xu,zero,C.germ hc zero⟩
  rw [eq];exact mu.inter (MeasurableSet.biUnion count fun B _=>chart_measured B)
theorem original_coord_bank (f:ℝ→Plane→ℂ){U:Set Plane}(mu:MeasurableSet U):
    ∃B:∀Y,PatchBank (f Y) (regularCurve (f Y) U),∀Y i,∀x∈(B Y).P i,∃j:Bool,((B Y).C i).τ=coordL j:=by
  choose B good using fun Y=>coordinate_patch_bank (F:=f Y) (measured_regular mu) (fun _ m=>m.2.1) (fun _ m=>m.2.2)
  exact ⟨B,good⟩
theorem physical_slow_active (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(ai:Indep A):
    ∃r>0,∀ᶠY:ℝ in atTop,∀x∈ball (planeCenter v) r,∀Q:LaurentOver (baseRing q (noneRows n)) k,Q≠0→
      ¬vectorRead (fixedMark w A (rawSlow A Q)) Y=ᶠ[𝓝 x]0:=by
  obtain ⟨r,rp,active⟩:=true_slow_germ hq sf w wb v vi A ai
  refine ⟨r,rp,?_⟩
  filter_upwards [(tendsto_nhdsWithin_iff.mp chartClock_tendsto).1.eventually (ball_mem_nhds _ rp),chartClock_tendsto.eventually self_mem_nhdsWithin] with Y ht nt
  intro x hx Q nz vanish
  have xc:pairVec x∈ball (imagCenter v) r:=(pairVec_center v ▸ pairVec_dist x (planeCenter v)).trans_lt hx
  apply active _ ht nt _ xc Q nz
  have cont:Continuous toPhys:=(continuous_apply (0:Fin 2)).prodMk (continuous_apply (1:Fin 2))
  have at':Tendsto toPhys (𝓝 (pairVec x)) (𝓝 x):=by simpa only [to_ofPhys] using cont.continuousAt.tendsto (x:=pairVec x)
  filter_upwards [at'.eventually vanish] with z zero;simpa only [vectorRead,of_toPhys,Pi.zero_apply] using zero
end EAC.ResultI.Weighted15.Divisor16
end
