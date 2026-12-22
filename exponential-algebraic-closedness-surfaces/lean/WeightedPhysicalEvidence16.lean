module
public import WeightedShellEntries16
public import StrictShellCanonical16
public import OrdinaryShellCollar16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal ContDiff
namespace EAC.ResultI.Weighted15.Shell16
variable {n:ℕ} {K:RadiusLaw n} {μ:Measure (Vec (n+1))} {M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ} {β:ℝ}
/-- Genuine coordinate motion laws for a single positive current give all six
angular contractions (and the positive time-energy joint law). The compact
collars allow Im t to approach zero. No angular Stokes or homogeneity of a
scalar contraction is supplied as an assumption. -/
theorem EntryLaws.evidence [IsFiniteMeasure μ] (W:EntryLaws K μ M β) (good:∀ᵐx ∂μ,x∈goodCylinder n)
    (li:∀i j,LocallyIntegrable (M i j) μ)(pos:∀ᵐx ∂μ,∀v,PositiveValue (rowForm (fun i j=>M i j x) v v))
    (coll:SixLocal (μ:=μ) M K.s timeReal (logIm n)):
    Evidence μ M K.s timeReal (logIm n) β:=by
  let A:=K.moving good
  let s:=K.s
  let l:=logIm n
  let b:=timeReal (n:=n)
  have E:DensityMove A (HermitianPair M s s) β:=by simpa only [add_zero] using W.pairMove good li (radiusEigen K) (radiusEigen K)
  have C:DensityMove A (HermitianPair M l s) β:=by simpa only [add_zero] using W.pairMove good li (logEigen K) (radiusEigen K)
  have F:DensityMove A (HermitianPair M l l) β:=by simpa only [add_zero] using W.pairMove good li (logEigen K) (logEigen K)
  have U:DensityMove A (shellLevi M s) β:=by simpa only [add_zero] using W.leviMove good li (radiusEigen K)
  have Bs:DensityMove A (HermitianPair M b s) (β+1):=by simpa only [add_zero] using W.pairMove good li (realEigen K) (radiusEigen K)
  have Bl:DensityMove A (HermitianPair M b l) (β+1):=by simpa only [add_zero] using W.pairMove good li (realEigen K) (logEigen K)
  have am (f g:Vec (n+1)→ℝ):AEMeasurable (HermitianPair M f g) μ:=
    pair_meas_ae M (fun i j=>(li i j).aestronglyMeasurable.aemeasurable) _ _
  have cr:AEMeasurable (shellLevi M s) μ:=by
    obtain ⟨N,mn,_,eq⟩:=measurable_current_version li
    apply (curvature_meas N mn s).aemeasurable.congr
    filter_upwards [eq] with x hx;simp only [shellLevi,hx]
  have pp (f:Vec (n+1)→ℝ):∀ᵐx ∂μ,0≤HermitianPair M f f x:=pos.mono fun x hx=>(hx (gradient f x)).2
  refine ⟨?_,?_,A.mz,A.my,A.joint _ _ F coll.F.1⟩
  · intro i;fin_cases i
    · exact A.finite _ β coll.E.1
    · exact A.finite _ β coll.C.1
    · exact A.finite _ β coll.C.2
    · exact A.finite _ β coll.F.1
    · exact A.finite _ β coll.U.1
    · exact A.finite _ β coll.U.2
  · refine ⟨A.positive _ _ E coll.E.1 (am _ _) (pp _),
      A.signed _ _ C coll.C (am _ _), A.positive _ _ F coll.F.1 (am _ _) (pp _),
      A.signed _ _ U coll.U cr,⟨β+1,_,A.signed _ _ Bs coll.Bs (am _ _)⟩,⟨β+1,_,A.signed _ _ Bl coll.Bl (am _ _)⟩⟩

theorem EntryLaws.physical_evidence [IsFiniteMeasure μ] (W:EntryLaws K μ M β) (good:∀ᵐx ∂μ,x∈goodCylinder n)
    (li:∀i j,LocallyIntegrable (M i j) μ)(pos:∀ᵐx ∂μ,∀v,PositiveValue (rowForm (fun i j=>M i j x) v v))
    (energy:LocallyIntegrable (fun x=>(M 0 0 x).re/|timeIm x|^2) μ)
    (time:∀H:Set (Vec n),IsCompact H→∃T:ℝ,∀ᵐx ∂μ,tailVec x∈H→|timeIm x|≤T):
    Evidence μ M K.s timeReal (logIm n) β:=
  W.evidence good li pos (six_local li pos good energy time K.w K.e K.a K.L K.ap K.lp K.deg K.p K.ep K.shift)
end EAC.ResultI.Weighted15.Shell16
end
