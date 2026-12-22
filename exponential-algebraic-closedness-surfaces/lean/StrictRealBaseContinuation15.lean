module
public import StrictOriginalSurfaceFreeze15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.StrictCone.Freeze15
open Hol
variable {n d:ℕ}

def PoleOn (r:ℝ) (f:ℂ→ℂ) := ∃k:ℕ,∃g:ℂ→ℂ,AnalyticOnNhd ℂ g (ball 0 r) ∧
    ∀t∈ball 0 r,t≠0→t^k*f t=g t

theorem PoleOn.hol {r:ℝ} {f:ℂ→ℂ} (an:AnalyticOnNhd ℂ f (ball 0 r)):PoleOn r f:=⟨0,f,an,by simp⟩
theorem PoleOn.div_time {r:ℝ} {f:ℂ→ℂ} (an:AnalyticOnNhd ℂ f (ball 0 r)) (k:ℕ):PoleOn r (fun t=>f t/t^k):=
  ⟨k,f,an,fun t _ tn=>by field_simp⟩
theorem PoleOn.add {r:ℝ} {f g:ℂ→ℂ} (A:PoleOn r f) (B:PoleOn r g):PoleOn r (fun t=>f t+g t):=by
  obtain ⟨k,F,a,e⟩:=A;obtain ⟨l,G,b,v⟩:=B
  refine ⟨k+l,fun t=>t^l * F t + t^k * G t,fun t mem=>((analyticAt_id.fun_pow l).fun_mul (a t mem)).fun_add ((analyticAt_id.fun_pow k).fun_mul (b t mem)),?_⟩
  intro t mem nt;dsimp only;rw [←e t mem nt,←v t mem nt,pow_add];ring
theorem PoleOn.mul {r:ℝ} {f g:ℂ→ℂ} (A:PoleOn r f) (B:PoleOn r g):PoleOn r (fun t=>f t*g t):=by
  obtain ⟨k,F,a,e⟩:=A;obtain ⟨l,G,b,v⟩:=B
  refine ⟨k+l,fun t=>F t * G t,fun t mem=>(a t mem).fun_mul (b t mem),?_⟩
  intro t mem nt;dsimp only;rw [←e t mem nt,←v t mem nt,pow_add];ring

theorem PoleOn.poly {r:ℝ} {f:ℂ→Vec n} (p:Vec n→ℂ) (P:Poly p) (a:∀j,PoleOn r (fun t=>f t j)):
    PoleOn r (fun t=>p (f t)):=by
  induction P with
  | c c=>exact PoleOn.hol analyticOnNhd_const
  | x i=>exact a i
  | add _ _ ih jh=>exact ih.add jh
  | mul _ _ ih jh=>exact ih.mul jh

theorem PoleOn.real_to_complex {r:ℝ} (rp:0<r) {f:ℂ→ℂ} (F:PoleOn r f)
    (zero:∀ᶠ t:ℝ in 𝓝[>]0,f (t:ℂ)=0):
    ∀t∈ball (0:ℂ) r,t≠0→f t=0:=by
  obtain ⟨k,g,a,e⟩:=F
  have at0:=a 0 (mem_ball_self rp)
  have zr:∀ᶠ t:ℝ in 𝓝[>]0,g (t:ℂ)=0:=by
    have be:∀ᶠ t:ℂ in 𝓝 0,t∈ball 0 r:=ball_mem_nhds _ rp
    have small:=Mero.real_ray.eventually (be.filter_mono nhdsWithin_le_nhds)
    filter_upwards [zero,small,self_mem_nhdsWithin] with t z ht nt
    have ne:(t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (ne_of_gt nt)
    rw [←e _ ht ne,z,mul_zero]
  have zg:g=ᶠ[𝓝 0](fun _=>0):=at0.eventually_eq_zero_or_eventually_ne_zero.resolve_right (fun no=>by
    obtain ⟨t,z,nz⟩:=(zr.and (Mero.real_ray.eventually no)).exists;exact nz z)
  intro t mem nt
  have h:=a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball 0 r).isPreconnected (mem_ball_self rp) zg mem
  exact (mul_eq_zero.mp ((e t mem nt).trans h)).resolve_left (pow_ne_zero k nt)

theorem physical_product_near {p:Vec d} {s:ℂ×Vec d→Vec n} (a:AnalyticAt ℂ s (0,p)):
    ∃r:ℝ,0<r ∧ ∀t∈ball (0:ℂ) r,∀b∈ball p r,AnalyticAt ℂ s (t,b):=by
  obtain ⟨r,rp,h⟩:=Metric.mem_nhds_iff.mp a.eventually_analyticAt
  exact ⟨r,rp,fun t ht b hb=>h (show (t,b)∈ball ((0:ℂ),p) r by
    rw [mem_ball,Prod.dist_eq,max_lt_iff];exact ⟨ht,hb⟩)⟩

theorem base_from_real {S:Set (Vec n)} (closed:ClosedPrime S) (X:ℂ→Vec n) {r:ℝ} (rp:0<r)
    (pole:∀j,PoleOn r (fun t=>X t j)) (base:∀ᶠ t:ℝ in 𝓝[>]0,X t∈S):
    ∀t∈ball (0:ℂ) r,t≠0→X t∈S:=by
  intro t mem nt;apply closed.2.1;intro f pf van
  exact (PoleOn.poly f pf pole).real_to_complex rp (base.mono fun u hu=>van _ hu) _ mem nt

end EAC.ResultI.StrictCone.Freeze15
end
