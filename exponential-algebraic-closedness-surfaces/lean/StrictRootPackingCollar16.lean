module
public import StrictFullPhysicalPacking16
public import StrictFullMassExhaust16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Metric Real Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open StrictCone StrictCone.Freeze15 Divisor16 Phase15 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {n:ℕ}{V:Set (Point n)}
theorem root_collar (w:WeightedContact V)(s:Fin 2→ℝ)(si:imagCenter s∈w.O){U:Set (ℂ×Vec 2)}(un:U∈𝓝 ((0:ℂ),imagCenter s))
    {O:Set (Vec 3)}(onb:O∈𝓝 (Freeze15.center s)){r:ℝ}(rp:0<r):
    ∃R,0<R ∧3*R≤r ∧∀t∈ball (0:ℂ) R,∀x∈ball (imagCenter s) (3*R),
      (t,x)∈U ∧ Fin.cons t x∈O ∧ AnalyticAt ℂ w.s (t,x):=by
  let pack:ℂ×Vec 2→Vec 3:=fun p=>Fin.cons p.1 p.2
  have ct:Continuous pack:=by
    apply continuous_pi;intro i;cases i using Fin.cases with
    | zero=>exact continuous_fst
    | succ i=>exact (continuous_apply i).comp continuous_snd
  have eq:pack (0,imagCenter s)=Freeze15.center s:=by
    funext j;cases j using Fin.cases with
    | zero=>exact (boundaryInclusion_head _).symm
    | succ i=>exact (boundaryInclusion_tail _ _).symm
  have ev:∀ᶠp:ℂ×Vec 2 in 𝓝 (0,imagCenter s),p∈U∧pack p∈O∧AnalyticAt ℂ w.s p:=
    Filter.Eventually.and (show ∀ᶠp in 𝓝 ((0:ℂ),imagCenter s),p∈U from un) (((eq ▸ ct.continuousAt.tendsto : Tendsto pack _ (𝓝 (Freeze15.center s))).eventually (show ∀ᶠp in 𝓝 (Freeze15.center s),p∈O from onb)).and (w.hol _ si).eventually_analyticAt)
  obtain ⟨δ,dp,hit⟩:=Metric.eventually_nhds_iff_ball.mp ev
  let R:=min δ r/4
  have pos:0<R:=by dsimp [R];positivity
  have top:3*R≤δ:=by dsimp [R];linarith [min_le_left δ r]
  refine ⟨R,pos,by dsimp [R];linarith [min_le_right δ r],?_⟩
  intro t ht x hx;apply hit;rw [mem_ball,Prod.dist_eq,max_lt_iff];exact ⟨(mem_ball.mp ht).trans_le (by linarith),(mem_ball.mp hx).trans_le top⟩
theorem tiny_fast_ball {a b:ℕ}(gap:a<b)(β u:ℝ)(up:0<u):∀ᶠY:ℝ in atTop,
    let T:=2*(4*(exp (β*Y^a))^3)^2
    exp (-u*Y^b)<1/(16*T^3):=by
  have h:=scale_absorb gap (18*β) (log (524288:ℝ)+log 1+100) u up
  filter_upwards [h] with Y acc
  dsimp only
  let M:ℝ:=16*(2*4^2)^3
  have pp:0<M:=by norm_num [M]
  have eq:16*(2*(4*exp (β*Y^a)^3)^2)^3=M*exp (18*(β*Y^a)):=by
    rw [show (18:ℝ)*(β*Y^a)=(18:ℕ)*(β*Y^a) by norm_num,exp_nat_mul];dsimp [M];ring
  rw [eq,lt_div_iff₀ (mul_pos pp (exp_pos _)),←exp_log pp,←exp_add,←exp_add,exp_lt_one_iff]
  have em:M=524288:=by norm_num [M]
  rw [em];linarith [show log (1:ℝ)=0 by simp]
end EAC.ResultI.Weighted15.Block16
end
