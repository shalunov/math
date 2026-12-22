module
public import OrdinaryControlledRay16
public import StrictNormalizedOrdinaryCenter16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Freeze15 Freeze15.Rows Phase15 FlatSlice16
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
def lift₁ (k:ℕ):WeightCone k→L[ℝ]Vec k:=ContinuousLinearMap.pi fun i=>Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
def re₁ (k:ℕ):Vec k→L[ℝ]WeightCone k:=ContinuousLinearMap.pi fun i=>Complex.reCLM.comp (ContinuousLinearMap.proj i)
def CoordinatesAt.anchor (_:CoordinatesAt F b):WeightCone (n-B.h):=realRows F.S (L.leading b)
def CoordinatesAt.rinput (C:CoordinatesAt F b)(z:ℝ×WeightCone (n-B.h)):Vec 3:=
  Fin.cons (z.1:ℂ) (imagCenter C.v + lift₁ 2 (C.read z.2))
def CoordinatesAt.numer (C:CoordinatesAt F b):Vec 3→Vec (n-B.h):=(integralRows F.S) ∘ L.S ∘ C.G
def CoordinatesAt.gap (C:CoordinatesAt F b)(z:ℝ×WeightCone (n-B.h)):WeightCone (n-B.h):=z.2 - re₁ _ (C.numer (C.rinput z))
theorem CoordinatesAt.rread (C:CoordinatesAt F b):C.read C.anchor=0:=by
  funext i
  have e:=congrFun C.eq i.succ
  have h:=congrArg Complex.re e
  change (F.pick C.e (L.S (center b)) i).re=(imagCenter C.v i).re at h
  change realRows F.S (L.leading b) (C.e i).val=0
  unfold OrdinaryLift.leading
  rw [←F.pick_real C.e (L.S (center b)) i];change ((F.pick C.e) (L.S (center b)) i).re=0;rw [h]
  simp [imagCenter,imagScalar]
theorem CoordinatesAt.ranchor (C:CoordinatesAt F b):C.rinput (0,C.anchor)=center C.v:=by
  funext i;cases i using Fin.cases with
  | zero=>exact Complex.ofReal_zero
  | succ i=>change (imagCenter C.v+lift₁ 2 (C.read C.anchor)) i=imagCenter C.v i;rw [C.rread,map_zero,add_zero]
theorem CoordinatesAt.numer_root (C:CoordinatesAt F b):re₁ _ (C.numer (center C.v))=C.anchor:=by
  change realVector (integralRows F.S (L.S (C.G (center C.v))))=realRows F.S (realVector (L.S (center b)))
  rw [C.atv];exact (Ordinary16.rows_re F.S _).symm
theorem CoordinatesAt.gap_base (C:CoordinatesAt F b):C.gap (0,C.anchor)=0:=by
  change C.anchor-re₁ _ (C.numer (C.rinput (0,C.anchor)))=0;rw [C.ranchor,C.numer_root,sub_self]
theorem CoordinatesAt.rinput_smooth (C:CoordinatesAt F b):ContDiff ℝ 1 C.rinput:=by
  apply contDiff_pi.mpr;intro i;cases i using Fin.cases with
  | zero=>exact Complex.ofRealCLM.contDiff.comp contDiff_fst
  | succ j=>exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 2=>ℂ) j).contDiff.comp (contDiff_const.add ((lift₁ 2).contDiff.comp (C.read.toContinuousLinearMap.contDiff.comp contDiff_snd)))
theorem CoordinatesAt.numer_an (C:CoordinatesAt F b)(an:AnalyticAt ℂ L.S (center b)):
    AnalyticAt ℂ C.numer (center C.v):=((integralRows F.S).toContinuousLinearMap.analyticAt _).comp ((C.atv.symm ▸ an).comp C.analyticG)
theorem CoordinatesAt.gap_smooth (C:CoordinatesAt F b)(an:AnalyticAt ℂ L.S (center b)):
    ContDiffAt ℝ 1 C.gap (0,C.anchor):=by
  have h:ContDiffAt ℝ 1 C.numer (C.rinput (0,C.anchor)):=C.ranchor.symm ▸ ((C.numer_an an).contDiffAt (n:=1)).restrict_scalars ℝ
  exact contDiffAt_snd.sub ((re₁ _).contDiff.contDiffAt.comp _ (h.comp _ C.rinput_smooth.contDiffAt))
theorem CoordinatesAt.gap_kernel (C:CoordinatesAt F b):
    ∀ᶠz in 𝓝 ((0:ℝ),C.anchor),C.gap z∈C.read.ker:=by
  have ct:Tendsto C.rinput (𝓝 ((0:ℝ),C.anchor)) (𝓝 (center C.v)):=C.ranchor ▸ C.rinput_smooth.continuous.continuousAt.tendsto
  filter_upwards [ct.eventually C.right] with z eq
  change C.read (C.gap z)=0
  funext j
  have hj:=congrArg Complex.re (congrFun eq.1 j.succ)
  change ((integralRows F.S (L.S (C.G (C.rinput z)))) (C.e j).val).re=(imagCenter C.v j+((C.read z.2 j:ℝ):ℂ)).re at hj
  change z.2 (C.e j).val-((integralRows F.S (L.S (C.G (C.rinput z)))) (C.e j).val).re=0
  rw [hj];simp [imagCenter,imagScalar,CoordinatesAt.read]
theorem CoordinatesAt.gap_partial (C:CoordinatesAt F b)(an:AnalyticAt ℂ L.S (center b)):
    partial16 C.gap (0,C.anchor)=C.N.toContinuousLinearMap:=by
  let r:=C.anchor
  let input:=fun u:WeightCone (n-B.h)=>imagCenter C.v+lift₁ 2 (C.read u)
  have ir:input r=imagCenter C.v:=by dsimp only [input,r];rw [C.rread,map_zero,add_zero]
  have idf:HasFDerivAt input ((lift₁ 2).comp C.read.toContinuousLinearMap) r:=
    ((lift₁ 2).hasFDerivAt.comp r C.read.toContinuousLinearMap.hasFDerivAt).const_add _
  have h:AnalyticAt ℂ C.res (imagCenter C.v):=by
    have a:AnalyticAt ℂ C.numer (boundaryInclusion 2 (imagCenter C.v)):=C.numer_an an
    exact a.comp ((boundaryInclusion 2).analyticAt _)
  have hr:HasFDerivAt C.res ((fderiv ℂ C.res (imagCenter C.v)).restrictScalars ℝ) (input r):=ir.symm ▸ h.differentiableAt.hasFDerivAt.restrictScalars ℝ
  let df:=(re₁ _).hasFDerivAt.comp r (hr.comp r idf)
  have sl:HasFDerivAt (fun z=>C.gap (0,z)) ((ContinuousLinearMap.id ℝ _)-((re₁ _).comp (((fderiv ℂ C.res (imagCenter C.v)).restrictScalars ℝ).comp ((lift₁ 2).comp C.read.toContinuousLinearMap)))) r:=by
    convert (hasFDerivAt_id r).sub df using 1
    funext u;have g:C.rinput (0,u)=boundaryInclusion 2 (input u):=by
      funext i;cases i using Fin.cases with
      | zero=>exact Complex.ofReal_zero
      | succ i=>rfl
    change u-re₁ _ (C.numer (C.rinput (0,u)))=u-re₁ _ (C.numer (boundaryInclusion 2 (input u)));rw [g]
  have co:=(C.gap_smooth an).differentiableAt one_ne_zero
  have cp:=co.hasFDerivAt.comp r (hasFDerivAt_prodMk_right (𝕜:=ℝ) (0:ℝ) r)
  have eq:=cp.unique sl
  exact eq
end EAC.ResultI.StrictCone.OrdLift16
end
