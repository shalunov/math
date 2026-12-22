module
public import WeightedWallLocalization15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate ContDiff ENNReal
namespace EAC.ResultI.Weighted15
open StrictCone (axis)
variable {n d:ℕ}

theorem cycleCoeff_zero_on_row (S:Set (Vec n)) (π:Vec n→Vec d) (P Q:Fin d→Normal14.BP n) (h:Vec n→ℂ)
    (i:Fin d) (zero:∀x∈S,eval x (P i)=0):cycleCoeff S π P Q h=0:=by
  unfold cycleCoeff;apply integral_eq_zero_of_ae;apply ae_of_all;intro u
  by_cases yes:Nonempty (FiberFrame S π u)
  · let F:=Classical.choice yes
    rw [frameTrace_eq _ (coeffForm_local h P Q) F]
    apply Finset.sum_eq_zero;intro k _
    have analytic:=F.good.self_of_nhds.1 k
    let g:=F.g k
    let p:Vec d→L[ℂ]ℂ:=.proj i
    have same:p∘projected P g=ᶠ[𝓝 u]fun _=>0:=by
      filter_upwards [F.good] with v hv
      have inS:g v∈S∩π ⁻¹' {v}:=hv.2.2 ▸ mem_range_self k
      exact zero _ inS.1
    have zder:=same.fderiv_eq (𝕜:=ℂ)
    rw [fderiv_comp u p.differentiableAt (projected_analytic P analytic).differentiableAt,p.fderiv,(hasFDerivAt_const 0 u (𝕜:=ℂ)).fderiv] at zder
    have pv:polyDet P g u=0:=by
      rw [polyDet,←hVolume_axis];apply Matrix.det_eq_zero_of_column_eq_zero i;intro j
      exact congrArg (fun H:Vec d→L[ℂ]ℂ=>H (axis j)) zder
    change h (g u)*polyDet P g u*_=0;rw [pv];ring
  · simp [frameTrace,yes]

namespace Fan
variable {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def livePair (S:Set (Vec n)) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (s:Pairs I J):Prop:=
    (∃x∈S,A s.1.1 x≠A s.1.2 x) ∧ (∃x∈S,B s.2.1 x≠B s.2.2 x)

def contactLocus (S:Set (Vec n)) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ):Set (Vec n):=
    S∩⋃s:{s:Pairs I J//livePair S A B s},{x|pairGap A s.1.1.1 s.1.1.2 x+pairGap B s.1.2.1 s.1.2.2 x=0}

theorem contactLocus_closed {S:Set (Vec n)} (sc:IsClosed S) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ):
    IsClosed (contactLocus S A B):=sc.inter (isClosed_iUnion_of_finite fun _=>isClosed_eq ((pairGap_cont A ..).add (pairGap_cont B ..)) continuous_const)

theorem live_support_test {S:Set (Vec n)} (pr:ClosedPrime S) {r:ℕ} (up:¬AtLeast S id (((r+1)+1)+1))
    (π:Vec n→Vec ((r+1)+1)) (p q:Fin r→Normal14.BP n)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (f:Vec n→ℂ) (fc:Continuous f) (fk:HasCompactSupport f)
    (away:tsupport f⊆(contactLocus S A B)ᶜ):
    wallCurrent S π p q f A B=0:=by
  apply wall_support_test pr (StrictCone.prime_usual_closed pr) up π p q A B f fc fk (livePair S A B)
  · intro i j k l dead h
    by_cases yes:∃x∈S,A i x≠A j x
    · have no:¬∃x∈S,B k x≠B l x:=fun hy=>dead ⟨yes,hy⟩
      apply cycleCoeff_zero_on_row S π _ _ h 1;intro x xs
      change eval x (linearPoly (B k-B l))=0;rw [linearPoly_eval,ContinuousLinearMap.sub_apply,sub_eq_zero];exact not_ne_iff.mp (fun ne=>no ⟨x,xs,ne⟩)
    · apply cycleCoeff_zero_on_row S π _ _ h 0;intro x xs
      change eval x (linearPoly (A i-A j))=0;rw [linearPoly_eval,ContinuousLinearMap.sub_apply,sub_eq_zero];exact not_ne_iff.mp (fun ne=>yes ⟨x,xs,ne⟩)
  · intro i j k l ok x hf xs eq
    exact away hf ⟨xs,mem_iUnion.mpr ⟨⟨((i,j),(k,l)),ok⟩,eq⟩⟩
end Fan
end EAC.ResultI.Weighted15
end
