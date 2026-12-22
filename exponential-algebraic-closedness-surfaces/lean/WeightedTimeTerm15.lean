module
public import WeightedTimeFold15
public import WeightedBranchEnergy15
public import WeightedSurfaceTrace15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n:ℕ}
theorem timeFold_regular {f:Vec (n+1)→ℂ} (fc:Continuous f) (fk:HasCompactSupport f):
    Continuous (timeFold f) ∧ HasCompactSupport (timeFold f):=by
  let K:=(fun z:Vec (n+1)=>z 0) '' tsupport f
  have kc:IsCompact K:=fk.image (continuous_apply 0)
  obtain ⟨M,bd⟩:=fk.exists_bound_of_continuousOn fc.continuousOn
  let b:=K.indicator (fun _:ℂ=>max 0 M)
  have bi:Integrable b volume:=(continuousOn_const.integrableOn_compact kc).integrable_indicator kc.measurableSet
  have dom (x:Vec n) (t:ℂ):‖f (timePair t x)‖≤b t:=by
    by_cases hz:timePair t x∈tsupport f
    · rw [show b t=max 0 M from Set.indicator_of_mem (show t∈K from ⟨_,hz,rfl⟩) _];exact (bd _ hz).trans (le_max_right ..)
    · rw [image_eq_zero_of_notMem_tsupport hz,norm_zero];apply indicator_nonneg (fun _ _=>le_max_left ..)
  constructor
  · apply continuous_iff_continuousAt.mpr;intro x
    apply continuousAt_of_dominated (bound:=b) (Eventually.of_forall (fun z=>(timeFold_slice_int fc fk z).aestronglyMeasurable)) (Eventually.of_forall (fun z=>ae_of_all _ (dom z))) bi
    apply ae_of_all;intro t;exact fc.continuousAt.comp (timePair_analytic (f:=fun _=>t) analyticAt_const analyticAt_id).continuousAt
  · let W:=tailVec '' tsupport f
    have wc:IsCompact W:=fk.image (continuous_iff_continuousAt.mpr fun y=>(tail_analytic y).continuousAt)
    apply HasCompactSupport.of_support_subset_isCompact wc;intro x hx;by_contra out
    exact hx (integral_eq_zero_of_ae (ae_of_all _ (fun t=>image_eq_zero_of_notMem_tsupport (fun m=>out ⟨timePair t x,m,rfl⟩))))

namespace Fan
variable {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
theorem edges_shift (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a:I→ℝ) (b:J→ℝ) (i j:I) (k l:J):
    ∀t:ℂ,∃d:Vec 2,∀x h,eval (timePair t x) (edgePolys (displace A a) (displace B b) i j k l h)=
      eval x (edgePolys A B i j k l h)+d h:=by
  intro t
  refine ⟨![(a i-a j:ℂ)*t,(b k-b l:ℂ)*t],?_⟩;intro x h
  fin_cases h <;>simp [edgePolys,displace_apply] <;>ring

theorem rotated_edge (P Q:Normal14.BP n) (g:Vec 3→Vec n) (u:Vec 3) (ag:AnalyticAt ℂ g u) (t:Normal14.BP n):
    polyDet (Fin.cons P (Fin.cons Q (fun _:Fin 1=>t))) g u=polyDet (Fin.cons t (![P,Q]:Fin 2→Normal14.BP n)) g u:=by
  let σ:Equiv.Perm (Fin 3):=(Equiv.swap 1 2).trans (Equiv.swap 0 1)
  have perm:(Fin.cons P (Fin.cons Q (fun _:Fin 1=>t)):Fin 3→Normal14.BP n)=Fin.cons t (![P,Q]:Fin 2→Normal14.BP n)∘σ:=by funext i;fin_cases i <;>rfl
  have sign:Equiv.Perm.sign σ=1:=by decide
  rw [perm,polyDet_perm _ σ _ _ ag,sign];simp

theorem mixed_time_term {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3) (π:Vec n→Vec 2)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a:I→ℝ) (b:J→ℝ) (i j:I) (k l:J)
    (f:Vec (n+1)→ℂ) (fc:Continuous f) (fk:HasCompactSupport f):
    let p:=mixedBank (displace A a) (displace B b) (fun _:Fin 1=>X 0) i j k l
    let q:=edgePolys A B i j k l
    cycleCoeff (cylinder S) (cylProjection π) p p f=cycleCoeff S π q q (timeFold f):=by
  intro p q
  let P:=edgePolys (displace A a) (displace B b) i j k l
  rw [←cycleCoeff_fold pr up π P q (edges_shift A B a b i j k l) f fc fk]
  unfold cycleCoeff;apply integral_congr_ae;apply ae_of_all;intro u
  by_cases h:Nonempty (FiberFrame (cylinder S) (cylProjection π) u)
  · simp only [frameTrace,dif_pos h];apply Finset.sum_congr rfl;intro m _
    simp only [coeffForm,p,P,mixedBank,edgePolys,rotated_edge _ _ _ u ((Classical.choice h).good.self_of_nhds.1 m)]
  · simp [frameTrace,h]
end Fan
end EAC.ResultI.Weighted15
end
