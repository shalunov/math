module
public import WeightedSliceDelta15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n r:ℕ}

theorem leviAction_const_test (S:Set (Vec n)) (π:Vec n→Vec ((r+1)+1)) (p q:Fin r→Normal14.BP n)
    (c:ℂ) (f H G:Vec n→ℂ):leviAction S π p q (fun x=>c*f x) H G=c*leviAction S π p q f H G:=by
  unfold leviAction;simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _=>Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun i _=>?_
  rw [←cycleCoeff_const_mul];apply congrArg _;funext x;ring

theorem time_test (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id 3) (π:Vec n→Vec 2)
    (f H G:Vec (n+1)→ℂ) (fc:Continuous f) (fs:HasCompactSupport f) (hs:Smooth H) (gs:Smooth G) (k:ℝ→ℝ) (kc:Continuous k):
    leviAction (cylinder S) (cylProjection π) (fun _:Fin 1=>X 0) (fun _:Fin 1=>X 0) (fun y=>(k (y 0).im:ℂ)*f y) H G=
      ∫t:ℂ,k t.im • timeAction S π f H G t:=by
  rw [levi_time_slice S pr up π (fun y:Vec (n+1)=>(k (y 0).im:ℂ)*f y) H G (by fun_prop) fs.mul_left hs gs]
  apply integral_congr_ae;apply ae_of_all;intro t
  change leviAction S π emptyRows emptyRows (fun z=>(k t.im:ℂ)*(f∘timePair t) z) _ _=_
  rw [leviAction_const_test];change _=k t.im • timeAction S π f H G t;rw [Complex.real_smul];rfl

namespace Fan
variable {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- The actual thin-wall slice of the displaced smoothed current is the
undisplaced surface action integrated in real time. No transverse intersection
is assumed. The widths of the two Newton walls are arbitrary fixed positives. -/
theorem displaced_slice (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id 3) (π:Vec n→Vec 2)
    (f:Vec (n+1)→ℂ) (fc:Continuous f) (fs:HasCompactSupport f)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a:I→ℝ) (b:J→ℝ) (ε δ:ℝ)
    (φ:ℝ→ℝ) (cont:Continuous φ) (int:Integrable φ volume) (unit:(∫v,φ v)=1)
    (w:ℕ→ℝ) (wp:∀m,0<w m) (wl:Tendsto w atTop (𝓝 0)):
    Tendsto (fun m=>leviAction (cylinder S) (cylProjection π) (fun _:Fin 1=>X 0) (fun _:Fin 1=>X 0)
      (fun y=>(thinKernel φ (w m) (y 0).im:ℂ)*f y) (wall (displace A a) ε) (wall (displace B b) δ))
      atTop (𝓝 (∫x:ℝ,leviAction S π emptyRows emptyRows (f∘timePair (x:ℂ)) (wall A ε) (wall B δ))):=by
  let H:=wall (displace A a) ε
  let G:=wall (displace B b) δ
  let E:=timeAction S π f H G
  have jc:Continuous E:=timeAction_continuous S pr up π _ _ _ fc fs (wall_smooth ..) (wall_smooth ..)
  have jh:HasCompactSupport E:=timeAction_compact S π _ _ _ fs
  have lim:=thin_limit φ cont int unit E jc jh w wp wl
  have real (x:ℝ):E x=leviAction S π emptyRows emptyRows (f∘timePair (x:ℂ)) (wall A ε) (wall B δ):=real_time_action .. 
  simp only [real] at lim;apply lim.congr;intro m
  exact (time_test S pr up π f H G fc fs (wall_smooth ..) (wall_smooth ..) (thinKernel φ (w m)) (continuous_const.mul (cont.comp (continuous_id.div_const _)))).symm
end Fan
end EAC.ResultI.Weighted15
end
