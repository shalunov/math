module
public import WeightedExactZeroWall15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical CompactlySupported ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n r:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem mixed_positive {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec n→Vec ((r+1)+1)) (p:Fin r→Normal14.BP n) (h:Vec n→ℝ) (hc:Continuous h) (hh:HasCompactSupport h) (pos:∀x,0≤h x)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) {a b:ℝ} (ap:0<a) (bp:0<b):
    0≤(leviAction S π p p (fun x=>(h x:ℂ)) (wall A a) (wall B b)).re:=by
  have d:=mixed_domination pr up π p p (fun _=>0) h continuous_const (HasCompactSupport.zero) hc hh (fun x=>by simpa using pos x) A B ap bp
  linarith [norm_nonneg (leviAction S π p p (fun _=>0) (wall A a) (wall B b))]

def realCC (g:C_c(Vec n,ℝ)) (x:Vec n):ℂ:=(g x:ℝ)
theorem realCC_cont (g:C_c(Vec n,ℝ)):Continuous (realCC g):=Complex.continuous_ofReal.comp g.continuous
theorem realCC_compact (g:C_c(Vec n,ℝ)):HasCompactSupport (realCC g):=g.hasCompactSupport.comp_left (by simp : (0:ℝ)=(0:ℂ))

def mixedPositiveMap {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec n→Vec ((r+1)+1)) (p:Fin r→Normal14.BP n) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ)
    {a b:ℝ} (ap:0<a) (bp:0<b):C_c(Vec n,ℝ)→ₚ[ℝ]ℝ:=by
  let act:=fun f=>leviAction S π p p f (wall A a) (wall B b)
  let L:=fun g:C_c(Vec n,ℝ)=>(act (realCC g)).re
  have sub (f g:C_c(Vec n,ℝ)):L (f-g)=L f-L g:=by
    have eq:=compact_test_sub pr up π p p (realCC f) (realCC g) (wall A a) (wall B b) (realCC_cont f) (realCC_cont g) (realCC_compact f) (realCC_compact g) (wall_smooth ..) (wall_smooth ..)
    have ff:realCC (f-g)=fun y=>realCC f y-realCC g y:=by funext y;simp [realCC]
    simpa only [L,act,ff,Complex.sub_re] using (congrArg Complex.re eq).symm
  exact {
    toFun:=L
    map_add':=fun f g=>by have eq:=sub (f+g) g;rw [add_sub_cancel_right] at eq;linarith
    map_smul':=fun c f=>by
      change L (c • f)=c*L f
      have eq:=leviAction_const_test S π p p (c:ℂ) (realCC f) (wall A a) (wall B b)
      have ff:realCC (c • f)=fun y=>(c:ℂ)*realCC f y:=by funext y;simp [realCC,smul_eq_mul]
      simp only [L,act,ff,eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    monotone':=fun f g fg=>by
      have z:0≤L (g-f):=mixed_positive pr up π p _ (g-f).continuous (g-f).hasCompactSupport (fun y=>sub_nonneg.mpr (fg y)) A B ap bp
      rw [sub] at z;linarith }
end EAC.ResultI.Weighted15.Fan
end
