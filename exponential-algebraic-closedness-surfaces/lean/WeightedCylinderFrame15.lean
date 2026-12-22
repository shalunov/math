module
public import WeightedCurrentDilation15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n e:ℕ}

def timePair (t:ℂ) (z:Vec n):Vec (n+1):=Fin.cons t z
def tailVec (y:Vec (n+1)):Vec n:=fun i=>y i.succ
@[simp] theorem timePair_zero (t:ℂ) (z:Vec n):timePair t z 0=t:=rfl
@[simp] theorem timePair_succ (t:ℂ) (z:Vec n) (i):timePair t z i.succ=z i:=rfl
@[simp] theorem tail_timePair (t:ℂ) (z:Vec n):tailVec (timePair t z)=z:=rfl
@[simp] theorem timePair_tail (y:Vec (n+1)):timePair (y 0) (tailVec y)=y:=by funext i;refine Fin.cases rfl (fun _=>rfl) i

def cylinder (S:Set (Vec n)):Set (Vec (n+1)):=tailVec ⁻¹' S
def cylProjection (π:Vec n→Vec e) (z:Vec (n+1)):Vec (e+1):=timePair (z 0) (π (tailVec z))
theorem time_analytic (v:Vec (e+1)):AnalyticAt ℂ (fun y:Vec (e+1)=>y 0) v:=(ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (e+1)=>ℂ) 0).analyticAt v
theorem tail_analytic (v:Vec (e+1)):AnalyticAt ℂ (tailVec (n:=e)) v:=analyticAt_pi_iff.mpr fun i=>(ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (e+1)=>ℂ) i.succ).analyticAt v
theorem timePair_analytic {d:ℕ} {f:Vec d→ℂ} {g:Vec d→Vec n} {v} (af:AnalyticAt ℂ f v) (ag:AnalyticAt ℂ g v):
    AnalyticAt ℂ (fun y=>timePair (f y) (g y)) v:=by
  apply analyticAt_pi_iff.mpr;intro i;refine Fin.cases af (fun j=>(analyticAt_pi_iff.mp ag) j) i

def liftedSheet (g:Vec e→Vec n) (v:Vec (e+1)):Vec (n+1):=timePair (v 0) (g (tailVec v))

/-- Every inverse sheet over the prescribed base lifts to a full sheet of
the displaced-cylinder parameterization; no new branches appear in time. -/
def FiberFrame.liftTime {u:Vec e} {S:Set (Vec n)} {π:Vec n→Vec e} (F:FiberFrame S π u) (t:ℂ):
    FiberFrame (cylinder S) (cylProjection π) (timePair t u) where
  J:=F.J
  g:=fun i=>liftedSheet (F.g i)
  good:=by
    have near:Tendsto (tailVec (n:=e)) (𝓝 (timePair t u)) (𝓝 u):=(tail_analytic _).continuousAt
    filter_upwards [near.eventually F.good] with v hv
    refine ⟨fun i=>timePair_analytic (time_analytic _) ((hv.1 i).comp (tail_analytic _)),?_,?_⟩
    · intro i j h;exact hv.2.1 (congrArg tailVec h)
    ext x;constructor
    · rintro ⟨xs,(px:cylProjection π x=v)⟩
      have eq:π (tailVec x)=tailVec v:=congrArg tailVec px
      have m:tailVec x∈S∩π ⁻¹' {tailVec v}:=⟨xs,eq⟩
      rw [hv.2.2] at m;obtain ⟨i,hi⟩:=m
      have et:x 0=v 0:=congrFun px 0
      exact ⟨i,(congrArg₂ timePair et.symm hi).trans (timePair_tail _)⟩
    · rintro ⟨i,rfl⟩
      have m:F.g i (tailVec v)∈S∩π ⁻¹' {tailVec v}:=by rw [hv.2.2];exact ⟨i,rfl⟩
      exact ⟨m.1,(congrArg (timePair (v 0)) m.2).trans (timePair_tail _)⟩

/-- Restricting a full cylinder bank back to one time gives precisely the
original fibers, including at bad base points for which neither bank exists. -/
def FiberFrame.sliceTime {u:Vec e} {S:Set (Vec n)} {π:Vec n→Vec e} {t:ℂ}
    (F:FiberFrame (cylinder S) (cylProjection π) (timePair t u)):FiberFrame S π u where
  J:=F.J
  g:=fun i v=>tailVec (F.g i (timePair t v))
  good:=by
    have an (w:Vec e):AnalyticAt ℂ (timePair t) w:=timePair_analytic analyticAt_const analyticAt_id
    filter_upwards [(an u).continuousAt.tendsto.eventually F.good] with v hv
    have m (i:F.J):F.g i (timePair t v)∈cylinder S∩cylProjection π ⁻¹' {timePair t v}:=by rw [hv.2.2];exact ⟨i,rfl⟩
    have et i:F.g i (timePair t v) 0=t:=congrFun (show cylProjection π (F.g i (timePair t v))=timePair t v from (m i).2) 0
    refine ⟨fun i=>(tail_analytic _).comp ((hv.1 i).comp (an v)),?_,?_⟩
    · intro i j eq;apply hv.2.1
      exact (timePair_tail _).symm.trans ((congrArg₂ timePair ((et i).trans (et j).symm) eq).trans (timePair_tail _))
    ext x;constructor
    · rintro ⟨xs,(px:π x=v)⟩
      have m':timePair t x∈cylinder S∩cylProjection π ⁻¹' {timePair t v}:=⟨xs,congrArg (timePair t) px⟩
      rw [hv.2.2] at m';obtain ⟨i,hi⟩:=m';exact ⟨i,congrArg tailVec hi⟩
    · rintro ⟨i,rfl⟩;exact ⟨(m i).1,congrArg tailVec (show cylProjection π (F.g i (timePair t v))=timePair t v from (m i).2)⟩
end EAC.ResultI.Weighted15
end
