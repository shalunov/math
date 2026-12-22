module
public import ECCountProjectedCones16
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix MvPolynomial
open scoped Classical
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Toric16.General16 Return14
variable {d n e m:ℕ}
theorem detect_piece {Z:Type} [TopologicalSpace Z] [BaireSpace Z] {I:Type} [Finite I]
    {G:Set Z} (U:I→Set Z) (cl:∀i,IsClosed (U i)) (sub:G⊆⋃i,U i) (live:(interior G).Nonempty):
    ∃i,(interior (U i)).Nonempty:=by
  classical
  by_contra! none
  have den(i:I):Dense (U i)ᶜ:=interior_eq_empty_iff_dense_compl.mp (none i)
  obtain ⟨x,hx⟩:=live
  have a:=mem_closure_iff_frequently.mp ((dense_iInter_of_isOpen (fun i=>(cl i).isOpen_compl) den) x)
  obtain ⟨y,far,hit⟩:=(a.and_eventually (isOpen_interior.mem_nhds hx)).exists
  obtain ⟨i,yi⟩:=mem_iUnion.mp (sub (interior_subset hit))
  exact (mem_iInter.mp far i) yi

theorem proj_has_rank {W:Set (Point n)} (M:Model W e) (N:Space n→L[ℝ]Space d)
    (live:(interior (N '' Trop W)).Nonempty):d≤e:=by
  obtain ⟨B,eq⟩:=true_order_cones M
  let P(a:↥B):=N.toLinearMap.comp (realRows a.val)
  have det:=detect_piece (G:=N '' Trop W) (fun a:↥B=>((P a).range:Set (Space d))) (fun a=>(P a).range.closed_of_finiteDimensional) (by
    rintro _ ⟨w,win,rfl⟩;rw [eq] at win;obtain ⟨j,jf,x,_,rfl⟩:=mem_iUnion₂.mp win;exact mem_iUnion.mpr ⟨⟨j,jf⟩,x,rfl⟩) live
  obtain ⟨a,hit⟩:=det
  have sur:=LinearMap.range_eq_top.mp ((P a).range.eq_top_of_nonempty_interior' hit)
  simpa using ((P a).finrank_le_finrank_of_surjective sur)

theorem visible_initial_component {V:HExp (e+1) (n+1) m} {c:Vec m}
    (livepoly:∃h,HEval V c h≠0) (N:Space n→L[ℝ]Space d) (up:e≤d)
    (live:(interior (N '' Trop (toricSupport V c))).Nonempty):
    ∃W:Set (Point n),W⊆toricSupport V c ∧ Model W d ∧ (interior (N '' Trop W)).Nonempty:=by
  classical
  let Y:=toricSupport V c
  obtain ⟨B,ir,eq⟩:=finite_closed_components Y (toric_support_closed V c)
  have sub(j:↥B):j.val⊆Y:=by rw [eq];exact fun x h=>mem_iUnion₂.mpr ⟨j.val,j.2,h⟩
  have pm(j:↥B):∃i≤e,Model j.val i:=intrinsic_model (ir _ j.2).1 (ir _ j.2).2 ⟨0,fun _ a=>(sub j a).1⟩ (toric_support_upper V c livepoly (sub j))
  choose f bound model using pm
  have bank:Trop Y=⋃j:↥B,Trop j.val:=by
    rw [eq];simpa [iUnion_subtype] using trop_finite_union B (fun a=>a) (fun a b=>(ir a b).1.1)
  have det:=detect_piece (G:=N '' Trop Y) (fun j:↥B=>N '' Trop j.val) (fun j=>projected_trop_closed (model j) N) (by rw [bank,image_iUnion]) live
  obtain ⟨j,hj⟩:=det
  have same:f j=d:=le_antisymm ((bound j).trans up) (proj_has_rank (model j) N hj)
  exact ⟨j.val,sub j,same ▸ model j,hj⟩
end EAC.ResultI.Phase15
end

