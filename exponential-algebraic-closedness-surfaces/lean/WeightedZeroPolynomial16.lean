module
public import WeightedAnalyticMoment16
public import Mathlib.LinearAlgebra.Lagrange
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory MeromorphicOn MeromorphicAt Set Metric Real Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
def zeroPolynomial (F:ℂ × ℂ → ℂ)(c:ℂ)(R:ℝ)(b:ℂ):Polynomial ℂ:=
  ∏u∈bank (fun z=>F (b,z)) c R,(X-C u)^(orderAt (fun z=>F (b,z)) c R u).toNat
theorem zeroPolynomial_monic (F:ℂ × ℂ → ℂ)(c:ℂ)(R:ℝ)(b:ℂ):(zeroPolynomial F c R b).Monic:=
  monic_prod_of_monic _ _ (fun u _=>(monic_X_sub_C u).pow _)
theorem degree_moment {F:ℂ × ℂ → ℂ}{c b:ℂ}{R:ℝ}
    (an:AnalyticOnNhd ℂ (fun z=>F (b,z)) (closedBall c R)):
    ((zeroPolynomial F c R b).natDegree:ℂ)=moment F c R (fun _=>1) b:=by
  rw [zeroPolynomial,natDegree_prod _ _ (fun u _=>((monic_X_sub_C u).pow _).ne_zero)]
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one,Nat.cast_sum,moment]
  apply Finset.sum_congr rfl;intro u _
  have e:0≤orderAt (fun z=>F (b,z)) c R u:=an.divisor_nonneg u
  exact_mod_cast Int.toNat_of_nonneg e
theorem degree_local {F:ℂ × ℂ → ℂ}{c:ℂ}{r R:ℝ}{U:Set ℂ}(op:IsOpen U)
    (rp:0<r)(lt:r<R)(an:AnalyticOnNhd ℂ F (U ×ˢ closedBall c R))
    (gap:∀b∈U,∀z∈closedBall c R,z∉ball c r→F (b,z)≠0){b:ℂ}(hb:b∈U):
    ∀ᶠw in 𝓝 b,(zeroPolynomial F c R w).natDegree=(zeroPolynomial F c R b).natDegree:=by
  let d:=fun b=> (zeroPolynomial F c R b).natDegree
  have e(w)(hw:w∈U):(d w:ℂ)=moment F c R (fun _=>1) w:=degree_moment (fun z hz=>(an _ ⟨hw,hz⟩).comp (analyticAt_const.prod analyticAt_id))
  have ac:=analytic_moment op rp lt an gap (h:=fun _=>1) (fun _ _=>analyticAt_const)
  have near:=((ac b hb).continuousAt.tendsto).eventually (ball_mem_nhds _ (show (0:ℝ)<1 by norm_num))
  filter_upwards [op.mem_nhds hb,near] with w hw close
  change d w=d b
  rw [dist_eq_norm] at close
  change ‖moment F c R (fun _=>1) w-moment F c R (fun _=>1) b‖<1 at close
  rw [←e _ hw,←e _ hb] at close
  have t:‖((d w:ℝ)-(d b:ℝ))‖<1:=by
    simpa only [←Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_natCast] using close
  rw [Real.norm_eq_abs,abs_lt] at t
  have i:(d w:ℤ)-(d b:ℤ)<1:=by exact_mod_cast t.2
  have j:(-1:ℤ)<(d w:ℤ)-(d b:ℤ):=by exact_mod_cast t.1
  omega
/-- Each evaluation of the monic root polynomial at a distant node has
a single-valued holomorphic logarithmic moment as its logarithm. -/
theorem eval_exp_moment {F:ℂ × ℂ → ℂ}{c b z:ℂ}{R:ℝ}
    (af:AnalyticOnNhd ℂ (fun w=>F (b,w)) (closedBall c R))
    (avoid:∀u∈bank (fun w=>F (b,w)) c R,z-u≠0):
    (zeroPolynomial F c R b).eval z=Complex.exp (moment F c R (fun u=>Complex.log (z-u)) b):=by
  simp only [zeroPolynomial,moment,eval_prod,eval_pow,eval_sub,eval_X,eval_C,Complex.exp_sum]
  apply Finset.prod_congr rfl;intro u hu
  have pos:0≤orderAt (fun w=>F (b,w)) c R u:=af.divisor_nonneg u
  let n:ℕ:=(orderAt (fun w=>F (b,w)) c R u).toNat
  have eq:(orderAt (fun w=>F (b,w)) c R u:ℂ)=(n:ℂ):=by exact_mod_cast (Int.toNat_of_nonneg pos).symm
  rw [eq,Complex.exp_nat_mul,Complex.exp_log (avoid u hu)]
end EAC.ResultI.Weighted15.Divisor16
end
