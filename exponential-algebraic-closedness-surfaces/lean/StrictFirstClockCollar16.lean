module
public import StrictFirstCanonicalSlice16
public import StrictOldMarkDerivatives16
public import ECCountFixedRingPole16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Metric
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Freeze15.Rows Block16
variable {n:ℕ}{V:Set (Point n)}
theorem fixed_ring_neighborhood (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    ∃O∈𝓝 (center v),IsOpen O ∧∃U>0, (∀z∈O,AnalyticAt ℂ w.s (unpack z) ∧ ‖w.s (unpack z)‖<U) ∧
      ∀p:Ring w,RingPole O (fun z=>clockRead _ p (z 0) (jointPhysical w z)):=by
  choose m u au eu using joint_poles w v vi
  let K(i:Fin n):=‖u i (center v)‖+1
  have near(i:Fin n):∀ᶠz in 𝓝 (center v),(z 0≠0→(z 0)^(m i)*jointPhysical w z i=u i z) ∧‖u i z‖<K i:=
    (eu i).and ((au i).continuousAt.norm.eventually (gt_mem_nhds (by dsimp [K];linarith)))
  let U:=‖w.s (unpack (center v))‖+1
  have an:AnalyticAt ℂ w.s (unpack (center v)):=by rw [unpack_center];exact w.hol _ vi
  have td: Tendsto unpack (𝓝 (center v)) (𝓝 (unpack (center v))):=(unpack_an _).continuousAt.tendsto
  have good:∀ᶠz in 𝓝 (center v),AnalyticAt ℂ w.s (unpack z) ∧ ‖w.s (unpack z)‖<U:=
    td.eventually (an.eventually_analyticAt.and (an.continuousAt.norm.eventually (gt_mem_nhds (by dsimp [U];linarith))))
  obtain ⟨O,inO,oo,vo⟩:=_root_.mem_nhds_iff.mp (good.and (Filter.eventually_all.mpr near))
  refine ⟨O,oo.mem_nhds vo,oo,U,by dsimp [U];positivity,fun z hz=>(inO hz).1,?_⟩;intro p
  apply RingPole.clock w _ p
  intro i;refine ⟨m i,K i,by dsimp [K];positivity,?_⟩;intro z hz nt _
  obtain ⟨eq,bd⟩:=(inO hz).2 i;rw [←norm_pow,←norm_mul,eq nt];exact bd.le
theorem line_collar {v:Vec 3}{O:Set (Vec 3)}(near:O∈𝓝 v):
    ∃δ>0,∀c:ℂ,∃ρ>0,∀z∈ball v δ,∀s∈ball (0:ℂ) (4*ρ),line c z s∈O:=by
  obtain ⟨e,ep,inside⟩:=Metric.mem_nhds_iff.mp near
  refine ⟨e/2,by positivity,?_⟩;intro c
  let q:Vec 3:=![0,-c,1]
  have eq(z:Vec 3)(s:ℂ):line c z s=z+s•q:=by ext i;fin_cases i <;> simp [line,q] <;> ring
  let ρ:=e/(10*(1+‖q‖));refine ⟨ρ,by dsimp [ρ];positivity,?_⟩
  intro z hz s hs;apply inside
  have hs':‖s‖<4*ρ:=by simpa using hs
  have kk:4*ρ*(1+‖q‖)<e/2:=by dsimp [ρ];field_simp;linarith
  rw [eq,mem_ball,dist_eq_norm_sub,show z+s•q-v=(z-v)+s•q by abel]
  apply (norm_add_le ..).trans_lt
  rw [norm_smul];have hz':‖z-v‖<e/2:=by simpa [mem_ball,dist_eq_norm_sub] using hz
  have :‖s‖*‖q‖≤(4*ρ)*(1+‖q‖):=mul_le_mul hs'.le (by linarith) (norm_nonneg _) (by dsimp [ρ];positivity)
  linarith
theorem atom_analytic (w:WeightedContact V)(c:ℂ)(z:Vec 3)(s:ℂ)(nt:z 0≠0)(an:AnalyticAt ℂ w.s (unpack (line c z s)))(p:Ring w):
    AnalyticAt ℂ (atom w c z p) s:=by
  have a:AnalyticAt ℂ (fun t=>jointPhysical w (line c z t)) s:=(Divisor16.joint_hol w (line c z s) nt an).comp (f:=line c z) (line_analytic c z s)
  apply Finset.analyticAt_fun_sum;intro i _
  exact ((view_analytic _ _).comp a).fun_mul analyticAt_const
theorem phase_analytic {k:ℕ}(w:WeightedContact V)(c:ℂ)(z:Vec 3)(s:ℂ)(nt:z 0≠0)(an:AnalyticAt ℂ w.s (unpack (line c z s)))(B:Rows k n)(r:Row k):
    AnalyticAt ℂ (phase w c z B r) s:=by
  have a:AnalyticAt ℂ (fun t=>jointPhysical w (line c z t)) s:=(Divisor16.joint_hol w (line c z s) nt an).comp (f:=line c z) (line_analytic c z s)
  unfold phase lin
  apply Finset.univ.analyticAt_fun_sum;intro i _
  exact analyticAt_const.mul (analyticAt_pi_iff.mp a i)
end EAC.ResultI.Weighted15.Leaf16.First
end


