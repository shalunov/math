module
public import ProjectiveEndsActualMix16
public import WeightedPeakAlternative16
@[expose] public section
noncomputable section
open Set Topology
namespace EAC.ResultI.Weighted15.BiProjective16
open Pivot15 Pivot15.Ends Block16 StrictInitial
variable {K:Type} [Field K] [Algebra ℂ K] {n m:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {R:Point n→Prop}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem mixed_of_no_contact (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (IC:InitialComponent V X)(B:Rows m n)(bs:Sat B)(fd:DefRows W X B)(mini:∀r,r<m→∀C:Rows r n,¬DefRows W X C)
    (no:¬∃h:WeightedContact V,h.onBase):
    ∃p∈atInfinity (addClosure V) (graphPoint B),p∈Eslow n m ∧p∈closure (atInfinity (addClosure V) (graphPoint B)\Eslow n m):=by
  obtain ⟨a,live⟩:=choose_initial_pivot IC
  exact from_finite_escape sf B fd ((original_peak_or_finite hq sf st M IC a live B bs fd mini).resolve_left no)
theorem original_mixed_chart (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (IC:InitialComponent V X)(bad:FiberDefect W X)(no:¬∃h:WeightedContact V,h.onBase):
    ∃m,∃B:Rows m n, Sat B ∧ DefRows W X B ∧ (∀r,r<m→∀C:Rows r n,¬DefRows W X C) ∧
    ∃(i:Fin n)(j:Fin m)(v:Vec ((n+1)+(m+1))), let Y:=model (addClosure V) B i.succ j.succ
       v∈Y ∧v (fastSlot 0)=0 ∧v (slowSlot 0)=0 ∧v∈closure {x∈Y|x (fastSlot 0)=0 ∧x (slowSlot 0)≠0} ∧
       (live (addClosure V) B i.succ j.succ).Nonempty:=by
  obtain ⟨m,B,bs,fd,mini⟩:=choose_saturated hq sf M bad
  obtain ⟨p,atf,hp,near⟩:=mixed_of_no_contact hq sf st M IC B bs fd mini no
  obtain ⟨i,j,ac,vm,vs,vq,mix⟩:=mixed_chart (addClosure V) B atf hp near
  refine ⟨m,B,bs,fd,mini,i,j,_,vm,vs,vq,mix,?_⟩
  have pp:=infinity_compact_member (addClosure V) B atf
  obtain ⟨v,⟨x,hx,rfl⟩,act⟩:=((mem_closure_iff_frequently.mp pp).and_eventually ((active_open ..).mem_nhds ac)).exists
  exact ⟨x,hx,act⟩
end EAC.ResultI.Weighted15.BiProjective16
end
