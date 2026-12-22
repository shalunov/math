module
public import ECCountCompactChart16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ}{J:Type}{W:Set (Point n)}{f:J→Vec n→ℂ}{c:SignedChart W (marks f) d}
variable {M:ℕ→Space n→L[ℝ]Space d}{r β:Space d}

def ChartRun.subseq (R:ChartRun c M r β)(σ:ℕ→ℕ)(st:Tendsto σ atTop atTop):ChartRun c M r β where
  idx:=R.idx∘σ
  cofinal:=R.cofinal.comp st
  center:=R.center
  core:=R.core
  w:=R.w∘σ
  near:=R.near.comp st
  live i:=R.live _
  a:=R.a∘σ
  logarithm i:=R.logarithm _
  bounded:=by obtain ⟨B,h,ok⟩:=R.bounded;exact ⟨B,h,fun i=>ok _⟩
  real:=R.real.comp st
  imag:=R.imag.comp st

theorem ChartRun.fixed_code (R:ChartRun c M r β)(b:Fin n→Bool)(h:Fin d→Bool):
    ∃R':ChartRun c M r β,R'.center=R.center ∧∃q:Row n,∀i,R'.a i=baseRaw c b h (R'.w i)+periodShift q:=by
  classical
  choose a eq using fun i=>monomial_log_code c b h (R.live i).2 (R.live i).1 (R.logarithm i)
  obtain ⟨B,bp,bd⟩:=R.bounded
  obtain ⟨K,codes⟩:=code_bound c B bp
  let T:=closedBall (0:Row n) K
  have fin:T.Finite:=(isCompact_closedBall (0:Row n) K).finite_of_discrete
  have stay(i):a i∈T:=by rw [show T=closedBall 0 K from rfl,mem_closedBall,dist_zero_right];exact codes _ _ _ _ _ (eq i) (bd i)
  have pick:∃ᶠi in atTop,∃q∈T,a i=q:=(Eventually.of_forall (fun i=>⟨a i,stay i,rfl⟩)).frequently
  obtain ⟨q,_,fr⟩:=(frequently_exists_finite fin).mp pick
  obtain ⟨σ,sm,ok⟩:=extraction_of_frequently_atTop fr
  exact ⟨R.subseq σ sm.tendsto_atTop,rfl,q,fun i=>(ok i) ▸ eq _⟩

theorem face_im_bounded (K:Finset (Fin d))(h:Fin d→Bool)(v:Vec d):
    ‖readFace K (imagVec (chartParamLog h v))‖≤2*Real.pi:=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i=>rotated_im_bound _ _)

theorem face_re_escape (K:Finset (Fin d))(h:Fin d→Bool)(w:ℕ→Vec d){v:Vec d}
    (wt:Tendsto w atTop (𝓝 v))(live:∀i,Torus (w i)){j:Fin d}(jm:j∈K)(zero:v j=0)(raw:h j=false):
    Tendsto (fun i=>‖readFace K (realVector (chartParamLog h (w i)))‖) atTop atTop:=by
  let s:=K.equivFin ⟨j,jm⟩
  have coord(i):readFace K (realVector (chartParamLog h (w i))) s=Real.log ‖w i j‖:=by
    simp only [readFace,s,Equiv.symm_apply_apply,realVector,chartParamLog,raw,rotatedLog,Complex.log_re]
  have cv:Tendsto (fun i=>‖w i j‖) atTop (𝓝 0):=by simpa only [zero,norm_zero] using (tendsto_pi_nhds.mp wt j).norm
  have pu:Tendsto (fun i=>‖w i j‖) atTop (𝓝[≠] 0):=tendsto_nhdsWithin_iff.mpr ⟨cv,Eventually.of_forall (fun i=>(norm_ne_zero_iff.mpr (live i j)))⟩
  have inf:=tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp pu)
  exact tendsto_atTop_mono (fun i=>by simp only [Function.comp_apply];rw [←coord i];exact norm_le_pi_norm (readFace K (realVector (chartParamLog h (w i)))) s) inf

end EAC.ResultI.Phase15
end


