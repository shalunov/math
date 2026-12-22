module
public import StrictBiProjectiveCharts16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Weighted15.BiProjective16
open Pivot15.Ends StrictInitial
variable {n m:ℕ}
def live (S:Set (Vec n))(B:Rows m n)(a:Fin (n+1))(b:Fin (m+1)):=S ∩ graphPoint B ⁻¹' active a b
def affine (S:Set (Vec n))(B:Rows m n)(a:Fin (n+1))(b:Fin (m+1)):Set (Vec ((n+1)+(m+1))):=(chart a b ∘ graphPoint B) '' live S B a b
def model (S:Set (Vec n))(B:Rows m n)(a:Fin (n+1))(b:Fin (m+1)):=hull (affine S B a b)
theorem live_iff (S:Set (Vec n))(B:Rows m n)(a:Fin (n+1))(b:Fin (m+1))(x:Vec n):
    x∈live S B a b ↔ x∈S ∧ hom x a≠0 ∧ hom (addMap B x) b≠0:=by
  change (_ ∧ _ ∧ _) ↔ _;simp only [active,graphPoint,pivot_iff,mem_setOf_eq]
theorem chart_aff (S:Set (Vec n))(B:Rows m n){a:Fin (n+1)}{b:Fin (m+1)}{x:Vec n}(hx:x∈live S B a b):
    chart a b (graphPoint B x)=pack (fun j=>hom x j/hom x a) (fun j=>hom (addMap B x) j/hom (addMap B x) b):=by
  have hv:=(live_iff S B a b x).mp hx
  change pack (normal a (proj (hom x))) (normal b (proj (hom (addMap B x))))=_
  rw [read_normal _ _ hv.2.1,read_normal _ _ hv.2.2]
theorem chart_member (S:Set (Vec n))(B:Rows m n){a:Fin (n+1)}{b:Fin (m+1)}{p:World n m}(hp:p∈graphClosure S B)(act:p∈active a b):
    chart a b p∈model S B a b:=by
  have h:p∈closure (graphPoint B '' live S B a b):=by
    apply mem_closure_iff_frequently.mpr
    apply ((mem_closure_iff_frequently.mp hp).and_eventually ((active_open a b).mem_nhds act)).mono
    rintro v ⟨⟨x,h,rfl⟩,a⟩;exact ⟨x,⟨h,a⟩,rfl⟩
  have z:=mem_closure_image (chart_cont act) h
  rw [image_image] at z
  intro f hf van
  obtain ⟨P,hP⟩:=as_polynomial hf
  have c:Continuous f:=by rw [funext hP];exact P.continuous_eval
  exact (closure_minimal (show affine S B a b ⊆ {v|f v=0} from van) (isClosed_eq c continuous_const)) z

theorem mixed_chart (S:Set (Vec n))(B:Rows m n){p:World n m}(hp:p∈atInfinity S (graphPoint B))(ep:p∈Eslow n m)
    (near:p∈closure (atInfinity S (graphPoint B) \ Eslow n m)):
    ∃(i:Fin n)(j:Fin m),
      let a:=i.succ;let b:=j.succ;let v:=chart a b p;let Y:=model S B a b
      p∈active a b ∧v∈Y ∧v (fastSlot 0)=0 ∧ v (slowSlot 0)=0 ∧
      v∈closure {x∈Y|x (fastSlot 0)=0 ∧ x (slowSlot 0)≠0}:=by
  obtain ⟨hn,hm⟩:=actual_matrices S B (infinity_compact_member S B hp)
  obtain ⟨a,ha⟩:=exists_pivot hn;obtain ⟨b,hb⟩:=exists_pivot hm
  have hp0:p.1 0 0=0:=at_inf_fast S B hp
  have eq0:p.2 0 0=0:=ep
  obtain ⟨i,rfl⟩:=Fin.exists_succ_eq.mpr (show a≠0 from fun e=>ha (e ▸ hp0))
  obtain ⟨j,rfl⟩:=Fin.exists_succ_eq.mpr (show b≠0 from fun e=>hb (e ▸ eq0))
  have ac:p∈active i.succ j.succ:=⟨ha,hb⟩
  obtain ⟨t,u⟩:=time_zero i.succ j.succ ac hn hm
  refine ⟨i,j,ac,chart_member S B (infinity_compact_member S B hp) ac,t.mpr hp0,u.mpr ep,?_⟩
  let A:=(atInfinity S (graphPoint B) \ Eslow n m)∩active i.succ j.succ
  have pp:p∈closure A:=mem_closure_iff_frequently.mpr ((mem_closure_iff_frequently.mp near).and_eventually ((active_open ..).mem_nhds ac))
  apply closure_mono _ (mem_closure_image (chart_cont ac) pp)
  rintro _ ⟨v,⟨⟨vx,ns⟩,av⟩,rfl⟩
  have root:=infinity_compact_member S B vx
  obtain ⟨h,h'⟩:=actual_matrices S B root
  obtain ⟨f,g⟩:=time_zero _ _ av h h'
  exact ⟨chart_member S B root av,f.mpr (at_inf_fast S B vx),mt g.mp ns⟩
end EAC.ResultI.Weighted15.BiProjective16
end
