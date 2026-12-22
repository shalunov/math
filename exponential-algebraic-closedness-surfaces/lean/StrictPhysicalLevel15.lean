module
public import StrictFreeFanRank15
public import StrictReturnedContact15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP StrictCone StrictCone.Freeze15
variable {d n k:ℕ} {J:Type} {V:Set (Point n)}
def chartIn (b:Space d) (z:ℝ×Space (d+k)):ℂ×Vec d:=
  ((z.1:ℂ),fun i=>imagCenter b i+(leftL d k z.2 i:ℂ))
def physicalGap (H:ℂ×Vec d→Vec k) (b:Space d) (z:ℝ×Space (d+k)):Space k:=
  fun i=>rightL d k z.2 i-(H (chartIn b z) i).re
def topWeight (H:ℂ×Vec d→Vec k) (b:Space d):Space k:=fun i=>(H (0,imagCenter b) i).re
theorem chartIn_ray (b:Space d) (r:Space k):chartIn b (0,extendL d k r)=(0,imagCenter b):=by
  apply Prod.ext;exact Complex.ofReal_zero
  funext i;change imagCenter b i+((leftL d k (extendL d k r) i:ℝ):ℂ)=imagCenter b i
  have eq:leftL d k (extendL d k r) i=0:=by
    change Fin.append (0:Fin d→_) (fun j=>ContinuousLinearMap.proj (R:=ℝ) j) (Fin.castAdd k i) r=0
    rw [Fin.append_left];rfl
  rw [eq];simp
theorem gap_zero (b:Space d) (H:ℂ×Vec d→Vec k):
    physicalGap H b (0,extendL d k (topWeight H b))=0:=by
  funext i;unfold physicalGap;rw [chartIn_ray,right_extend];simp [topWeight]
theorem gap_smooth (b:Space d) (H:ℂ×Vec d→Vec k) (an:AnalyticAt ℂ H (0,imagCenter b)) (r:Space k):
    ContDiffAt ℝ 1 (physicalGap H b) (0,extendL d k r):=by
  let z:ℝ×Space (d+k):=(0,extendL d k r)
  have c:ContDiffAt ℝ 1 (chartIn (k:=k) b) z:=by
    apply ContDiffAt.prodMk
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp z contDiffAt_fst
    · apply contDiffAt_pi.mpr;intro i
      exact contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin d=>ℝ) i).contDiff.comp ((leftL d k).contDiff.comp contDiff_snd)).contDiffAt))
  have ac:ContDiffAt ℝ 1 H (chartIn b z):=by rw [show chartIn b z=(0,imagCenter b) from chartIn_ray b r];exact (an.contDiffAt (n:=1)).restrict_scalars ℝ
  apply contDiffAt_pi.mpr;intro i
  have val:=((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin k=>ℂ) i).restrictScalars ℝ).contDiff.contDiffAt.comp z (ac.comp z c)
  exact (((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin k=>ℝ) i).contDiff.comp ((rightL d k).contDiff.comp contDiff_snd)).contDiffAt.sub (Complex.reCLM.contDiff.contDiffAt.comp z val))

/-- Augment the true ambient coordinates by independent chart variables divided
by the pole scale. This is a rational graph-code transformation, not a new
row-basis or a rank requirement on the original chart coordinates. -/
def augmented (b:Space d) (M:ℕ) (A:Rows k n) (z:Vec (d+1)) (y:Vec n):Vec (d+k):=
  Fin.append (fun i=>(z i.succ-imagCenter b i)/z 0^M) (addMap A y)
theorem augmented_code (b:Space d) (M:ℕ) (A:Rows k n):codedMap (augmented b M A):=by
  intro α U z y zf yf j
  cases j using Fin.addCases with
  | left j=>
    simp only [augmented,Fin.append_left,sub_eq_add_neg]
    exact ((zf j.succ).add (.const _)).div (expr_pow (zf 0) M)
  | right j=>simpa only [augmented,Fin.append_right] using add_terms A yf j
end EAC.ResultI.Phase15
end
