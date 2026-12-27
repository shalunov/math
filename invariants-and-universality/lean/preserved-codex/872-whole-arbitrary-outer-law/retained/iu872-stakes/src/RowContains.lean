import RowMeet

/-! A stable set supplies the exact conditional constancy required by
FiberSlice. Diffuseness forces every marked input to lie in that set. -/
namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 4000000

namespace Ops.Model
variable {M : Ops V} (h : M.Model)
variable {I D a q L F H C J K G x y i n : V}
local notation "X" => M.El (h.space I D)

namespace ArrayData
variable {h} (A : h.ArrayData D q I a)
local notation "R" => M.El (h.space I h.tape)

def Marks (G L C : V) (x : X) := ∀ i : M.El I, M.E i.val C ↔
  ∃ u v, M.App x.val i.val u ∧ M.App G x.val v ∧ M.App L u v

theorem marks_internal (G L C : V) : M.Internal (h.space I D) (Marks (I:=I) (D:=D) (h:=h) G L C) := by
  refine h.intro_test _ (fun x => ∀ i, M.E i I → (M.E i C ↔
    ∃ u v, M.App x i u ∧ M.App G x v ∧ M.App L u v)) (by zf_form) ?_
  intro x
  exact ⟨fun a i => a _ i.property,fun a i e => a ⟨i,e⟩⟩

end ArrayData
end Ops.Model

namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {I D a q L F H C J K G x y i n : V}
local notation "X" => z.ops.El (z.model.space I D)
local notation "R" => z.ops.El (z.model.space I z.model.tape)

theorem row_const (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (fg : z.ops.IsFun G (z.model.space I D) D)
    (sf : z.ops.Sub F I) (fix : A.Stable G F) : A.RowConst G F := by
  intro H diff
  have full := (z.fiber_split_iff A (z.array_zero_one d A) sf diff
    (A.fixed_internal G F)).mp fix
  apply z.model.row_ae_mono full
  intro t sec
  obtain ⟨y,good⟩ := z.model.fiber_point sec
  obtain ⟨w,fw,tw,yw⟩ := z.model.dyadic_patch sf diff
    (z.model.space_iff.mp t.property) (z.model.space_iff.mp y.property)
  let u : R := ⟨w,z.model.space_iff.mpr fw⟩
  obtain ⟨v,hv,gv,_⟩ := fg.2 _ (A.draws.eval u).property
  refine ⟨v,hv,(A.row_section d.cover sf diff u t tw (fun x => z.ops.App G x.val v)).mpr ?_⟩
  exact z.model.row_ae_mono (good u tw yw) fun _ e => e v gv

theorem row_contains (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (fg : z.ops.IsFun G (z.model.space I D) D)
    (sc : z.ops.Sub C I) (inc : A.Prob (Ops.Model.ArrayData.Marks (h:=z.model) (I:=I) (D:=D) G L C))
    (sf : z.ops.Sub F I) (fix : A.Stable G F) : z.ops.Sub C F := by
  intro i ic
  have hi := sc i ic
  apply Classical.byContradiction
  intro ni
  have full := (z.row_mix_iff d A sf (Ops.Model.ArrayData.marks_internal G L C)).mp inc
  obtain ⟨w,good,tab⟩ := z.model.fiber_point (z.model.ae_meet A.subset fix full)
  obtain ⟨v,hv,gv,_⟩ := fg.2 _ (A.draws.eval w).property
  obtain ⟨t,ht,qt⟩ := d.cover.2 _ hv
  have av := z.avoid_oracle A.subset hi ht
  obtain ⟨r,⟨same,marks⟩,avoid⟩ := z.model.fiber_point
    (z.model.ae_meet A.subset (z.model.ae_meet A.subset good tab) av)
  obtain ⟨u,v',iu,gv',uv⟩ := (marks ⟨i,hi⟩).mp ic
  obtain rfl := z.model.app_unique fg (same v gv) gv'
  have read := (((z.model.hybrid_spec F _ _ i u).mp iu).resolve_left (fun p => ni p.1)).2
  obtain ⟨fw,_,draw⟩ := (A.draw_iff _ _).mp (A.draws.rep.2 r)
  obtain ⟨b,hb,ab,_⟩ := A.param.2 _ hi
  obtain ⟨x,hx,rx,_⟩ := fw.2 _ hi
  obtain ⟨y,flat,qy⟩ := draw _ hi _ _ _ ab rx read
  have proj := (z.model.join_proj hb hx (z.model.app_mem d.cover.1 qy).1 flat).2
  exact avoid _ rx (z.model.turing_trans proj ((d.order _ _ _ _ qy qt).mp uv))

end ZFAD
end IU872.ZF

