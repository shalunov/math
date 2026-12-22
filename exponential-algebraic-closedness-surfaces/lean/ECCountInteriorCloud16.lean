module
public import ECCountFaceCloud16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ}{J:Type}{W:Set (Point n)}{f:J→Vec n→ℂ}

theorem empty_remainder (c:SignedChart W (marks f) d)(b h)(q:Row n)(v:Vec d):
    restLog c ∅ b h q v=baseRaw c b h v+periodShift q:=by
  have eq:dropLog ∅ h v=chartParamLog h v:=by funext j;simp [dropLog,chartParamLog]
  funext i;simp [restLog,baseRaw,eq]
theorem empty_exp (c:SignedChart W (marks f) d)(b h)(q:Row n)(v:Vec d)
    (vb:v∈ball 0 (2*c.rad))(vt:Torus v):expo (restLog c ∅ b h q v)=c.orig v:=by
  have eq:=empty_remainder c b h q v
  funext i;change Complex.exp (restLog c ∅ b h q v i)=c.orig v i
  rw [eq]
  have same:Complex.exp ((baseRaw c b h v+periodShift q) i)=Complex.exp (baseRaw c b h v i):=
    Complex.exp_eq_exp_iff_exists_int.mpr ⟨q i,rfl⟩
  rw [same];change Complex.exp (_+lin _ _)=_
  rw [Complex.exp_add,←chi_expo]
  have expa:expo (chartParamLog h v)=v:=funext (fun j=>rotated_exp _ (vt j))
  rw [expa];change Complex.exp (rotatedLog (b i) (c.unit (.inl i) v))*_=_
  rw [rotated_exp _ (c.unit_at _ _ vb).2];exact (c.mark (.inl i) v vb vt).symm

/-- A local holomorphic logarithm of a genuine marked chart over the prescribed
modulus. Its projected derivative is complex invertible; the selected angle
is not required to come from a rational row. -/
def Landed (W:Set (Point n))(f:J→Vec n→ℂ)(N:Space n→L[ℝ]Space d)(r β:Space d):Prop:=
  ∃g:Vec d→Vec n,∃v:Vec d,AnalyticAt ℂ g v ∧N (realVector (g v))=r ∧N (imagVec (g v))=β ∧
  Function.Injective (fderiv ℂ (extendReal N.toLinearMap∘g) v) ∧
  ∀ᶠw in 𝓝 v,expo (g w)∈Prod.snd '' W ∧∀j,f j (expo (g w))≠0

theorem interior_angles (c:SignedChart W (marks f) d)(b h)(q:Row n)
    (M:ℕ→Space n→L[ℝ]Space d)(N:Space n→L[ℝ]Space d)(mt:Tendsto M atTop (𝓝 N))(r:Space d):
    ∀ᵐβ:Space d,∀R:ChartRun c M r β,Torus R.center→AnalyticAt ℂ (restLog c ∅ b h q) R.center→
      (∀i,R.a i=baseRaw c b h (R.w i)+periodShift q)→Landed W f N r β:=by
  let g:=restLog c ∅ b h q
  let F:=extendReal N.toLinearMap∘g
  have avoid:∀ᵐβ:Space d,β∉criticalSlice F r:=by apply ae_iff.mpr;simpa using critical_angles_null d F r
  filter_upwards [avoid] with β good R tor an codes
  have wv:Tendsto R.a atTop (𝓝 (g R.center)):=by
    apply (an.continuousAt.tendsto.comp R.near).congr'
    exact Eventually.of_forall (fun i=>(empty_remainder c b h q _).trans (codes i).symm)
  have rv:N (realVector (g R.center))=r:=tendsto_nhds_unique
    (moving_input (mt.comp R.cofinal) (continuous_realVector.continuousAt.tendsto.comp wv)) R.real
  have iv:N (imagVec (g R.center))=β:=tendsto_nhds_unique
    (moving_input (mt.comp R.cofinal) (continuous_imagVec.continuousAt.tendsto.comp wv)) R.imag
  have fa:AnalyticAt ℂ F R.center:=((extendReal _).analyticAt _).comp an
  refine ⟨g,R.center,an,rv,iv,not_not.mp (fun bad=>good ⟨_,fa,(extend_read ..).1.trans rv,(extend_read ..).2.trans iv,bad⟩),?_⟩
  have inside:R.center∈ball 0 (2*c.rad):=closedBall_subset_ball (by linarith [c.positive]) R.core
  have tv:∀ᶠw in 𝓝 R.center,Torus w:=Filter.eventually_all.mpr (fun j=>(continuous_apply j).continuousAt.eventually_ne (tor j))
  filter_upwards [tv,isOpen_ball.mem_nhds inside] with w tw wb
  rw [show expo (g w)=c.orig w from empty_exp c b h q w wb tw]
  refine ⟨(c.genuine w wb tw).2,fun j=>?_⟩
  have mark:f j (c.orig w)=c.unit (.inr j) w*chi (c.order (.inr j)) w:=c.mark (.inr j) w wb tw
  rw [mark];exact mul_ne_zero (c.unit_at _ _ wb).2 (mon_torus (fun _:Fin 1=>c.order (.inr j)) tw 0)
end EAC.ResultI.Phase15
end

