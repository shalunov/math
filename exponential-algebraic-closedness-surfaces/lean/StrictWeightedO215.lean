module
public import StrictCommonO215
public import StrictWeightedEnlarged15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.Freeze15 StrictCone.Freeze15.Rows Return14
variable {n:ℕ} {V:Set (Point n)}
theorem inter_near {E:Type*} [TopologicalSpace E] {P Q:E→Prop} {v:E}
    (p:∃ᶠ b in 𝓝 v,∀ᶠ y in 𝓝 b,P y) (q:∀ᶠ w in 𝓝 v,∃ᶠ b in 𝓝 w,Q b):
    ∃ᶠ b in 𝓝 v,P b ∧ Q b:=by
  intro bad
  obtain ⟨b,pq,qq,bb⟩:=(p.and_eventually (q.and bad.eventually_nhds)).exists
  obtain ⟨y,hy,py,byy⟩:=(qq.and_eventually (pq.and bb)).exists
  exact byy ⟨py,hy⟩

def outside {X:Vec 3→Vec n} {v:Vec 3} (D:FullBlock X v):Set (Row n):=
  {q | ∃i∉D.I,(Matrix.vecMul q D.D) i≠0}

theorem weighted_O1_O2 (surf:Surface V) (w:WeightedContact V) (onB:w.onBase) (v:Fin 2→ℝ) (box:v∈w.box):
    ∃D:FullBlock (jointPhysical w) (center v),Indep D.L ∧
      ∃τ:Vec 3→CoordRing (productBase (addClosure V) D.h)→ₐ[ℂ]ℂ,
      (∀ᶠ z in 𝓝 (center v),z 0≠0→baseSlot _ (τ z)=physicalSlot w D.L z) ∧
      ∃K:ℕ,∃j:{q:Row n//q∈outside D}→ℕ,(∀q,j q+1≤K) ∧
      ∀{J:Type} [Fintype J] (A Q:J→CoordRing (productBase (addClosure V) D.h)),(∀i,Q i≠0)→
        ∀c:CoordRing (productBase (addClosure V) D.h),c≠0→
          ∃k:J→ℤ,∃u:J→Vec 3→ℂ,∃ᶠ b in 𝓝 v,CoefficientsOn τ A Q c (center b) k u ∧
            ∀q:{q:Row n//q∈outside D},∃h,OrderUnit (fun z=>lin q.val (jointPhysical w z)) (center b) (-((j q+1:ℕ):ℤ)) h:=by
  obtain ⟨D,ind,τ,phys,allq⟩:=weighted_enlarged_freeze surf w onB v box
  have non (q:Row n) (hq:q∈outside D):¬Removable (fun z=>lin q (jointPhysical w z)) (center v):=by
    rintro ⟨h,ha,e⟩
    have good:RegularRow (jointPhysical w) (center v) q:=⟨h,ha,e.mono (fun z hz nz=>(hz nz).symm)⟩
    obtain ⟨i,io,ni⟩:=hq
    exact ni ((D.complete q).mp good i io)
  obtain ⟨K,j,small,freq⟩:=common_O2_near v (jointPhysical w) (joint_poles w v (w.inside v box)) _ non
  refine ⟨D,ind,τ,phys,K,j,small,?_⟩
  intro J _ A Q nq c nc
  obtain ⟨k,u,openq⟩:=allq A Q nq c nc
  exact ⟨k,u,inter_near (openq.mono (fun b hb=>centers_cont.continuousAt.tendsto.eventually hb)) freq⟩
end EAC.ResultI.Phase15
end
