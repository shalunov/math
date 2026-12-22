module
public import WeightedSliceContinuity15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n:ℕ}
def timeAction (S:Set (Vec n)) (π:Vec n→Vec 2) (f H G:Vec (n+1)→ℂ) (t:ℂ):ℂ:=
  leviAction S π emptyRows emptyRows (f∘timePair t) (H∘timePair t) (G∘timePair t)

theorem cycleCoeff_zero (S:Set (Vec n)) {e:ℕ} (π:Vec n→Vec e) (p q:Fin e→Normal14.BP n):
    cycleCoeff S π p q (fun _=>0)=0:=by
  unfold cycleCoeff;apply integral_eq_zero_of_ae;apply ae_of_all;intro v;by_cases yes:Nonempty (FiberFrame S π v)
  · simp [frameTrace,yes,coeffForm]
  · simp [frameTrace,yes]

theorem timeAction_continuous (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id 3) (π:Vec n→Vec 2)
    (f H G:Vec (n+1)→ℂ) (fc:Continuous f) (fs:HasCompactSupport f) (hs:Smooth H) (gs:Smooth G):
    Continuous (timeAction S π f H G):=by
  let h:=fun (l j k i:Fin n) (y:Vec (n+1))=>leviCoeff i.succ j.succ H y*f y*leviCoeff k.succ l.succ G y
  have cont (l j k i:Fin n):Continuous (fun t=>cycleCoeff S π (doubleBank i k emptyRows) (doubleBank j l emptyRows) (h l j k i∘timePair t)):=
    slice_continuous S pr up π _ _ _ (((leviCoeff_smooth _ _ hs).continuous.mul fc).mul (leviCoeff_smooth _ _ gs).continuous) fs.mul_left.mul_right
  have eq:timeAction S π f H G=fun t=>∑l,∑j,∑k,∑i,cycleCoeff S π (doubleBank i k emptyRows) (doubleBank j l emptyRows) (h l j k i∘timePair t):=by
    funext t;simp only [timeAction,leviAction,slice_coeff H hs,slice_coeff G gs];rfl
  rw [eq];exact continuous_finsetSum _ (fun l _=>continuous_finsetSum _ (fun j _=>continuous_finsetSum _ (fun k _=>continuous_finsetSum _ (fun i _=>cont l j k i))))

theorem timeAction_compact (S:Set (Vec n)) (π:Vec n→Vec 2) (f H G:Vec (n+1)→ℂ) (fs:HasCompactSupport f):
    HasCompactSupport (timeAction S π f H G):=by
  let K:=(fun y:Vec (n+1)=>y 0) '' tsupport f
  have kc:IsCompact K:=fs.image (continuous_apply 0)
  apply HasCompactSupport.of_support_subset_isCompact kc;intro t ht
  by_contra out
  have no (z:Vec n):f (timePair t z)=0:=image_eq_zero_of_notMem_tsupport fun mem=>out ⟨_,mem,rfl⟩
  exact ht (by simp [timeAction,leviAction,Function.comp_apply,no,cycleCoeff_zero])

namespace Fan
variable {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def displace (A:I→Vec n→L[ℂ]ℂ) (a:I→ℝ) (i:I):Vec (n+1)→L[ℂ]ℂ:=
  (A i).comp (.pi (fun j=>.proj j.succ))+(a i:ℂ) • .proj 0

theorem displace_apply (A:I→Vec n→L[ℂ]ℂ) (a:I→ℝ) (i:I) (t:ℂ) (z:Vec n):
    displace A a i (timePair t z)=A i z+(a i:ℂ)*t:=rfl

/-- A real time leaves both true smoothed potentials unchanged. The
displacement's velocities are independent real marks, not a choice of phases
or of signs of the faces. -/
theorem real_time_wall (A:I→Vec n→L[ℂ]ℂ) (a:I→ℝ) (ε t:ℝ):
    wall (displace A a) ε ∘ timePair (t:ℂ)=wall A ε:=by
  funext z
  simp [wall,potential,partition,terms,displace_apply,Complex.mul_im]

theorem real_time_action (S:Set (Vec n)) (π:Vec n→Vec 2) (f:Vec (n+1)→ℂ)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a:I→ℝ) (b:J→ℝ) (ε δ t:ℝ):
    timeAction S π f (wall (displace A a) ε) (wall (displace B b) δ) (t:ℂ)=
      leviAction S π emptyRows emptyRows (f∘timePair (t:ℂ)) (wall A ε) (wall B δ):=by
  simp only [timeAction,real_time_wall]
end Fan
end EAC.ResultI.Weighted15
end
