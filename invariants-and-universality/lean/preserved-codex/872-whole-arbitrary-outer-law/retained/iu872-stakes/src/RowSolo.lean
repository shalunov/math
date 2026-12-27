import RowUnary

/-! A nonconstant slice with no incidence yields a single internal
degree endomorphism, with diffuse output and a.e. noncomputation
on an actual one-row input law. -/
namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 4000000

namespace Ops.Model
variable {M : Ops V} (h : M.Model)
variable {I D a q L F H C J K G x y i n : V}
local notation "X" => M.El (h.space I D)

def SoloFailure (D q L : V) :=
  ∃ i J b g, (∀ j, M.E j J ↔ j = i) ∧ M.IsFun g D D ∧
    ∃ B : h.ArrayData D q J b,
      B.Prob (fun y => ∀ u, M.App y.val i u → ∀ v, M.App g u v → ¬ M.App L u v) ∧
      ∀ v, M.E v D → B.Prob fun y => ∀ u, M.App y.val i u → ¬ M.App g u v

end Ops.Model

namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {I D a q L F H C J K G x y i n : V}
local notation "X" => z.ops.El (z.model.space I D)
local notation "R" => z.ops.El (z.model.space I z.model.tape)

theorem row_solo (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (fg : z.ops.IsFun G (z.model.space I D) D)
    (inc : A.Prob (Ops.Model.ArrayData.Marks (h:=z.model) (I:=I) (D:=D) G L C))
    (hi : E i I) (nc : ¬ E i C) (ef : ∀ j, E j F ↔ E j I ∧ ¬ j = i)
    (fail : ¬ A.Stable G F) : z.model.SoloFailure D q L := by
  have sf : z.ops.Sub F I := fun _ e => ((ef _).mp e).1
  have full := (z.row_mix_iff d A sf (Ops.Model.ArrayData.marks_internal G L C)).mp inc
  have esc := z.row_escape d A fg sf fail
  obtain ⟨r,tab,dif⟩ := z.model.fiber_point (z.model.ae_meet A.subset full esc)
  let x := A.draws.eval r
  obtain ⟨g,funG,eg⟩ := z.model.one_slice x hi ef fg
  obtain ⟨J,ej⟩ := z.model.sep I (fun j => j = i) (by zf_form)
  have sj : z.ops.Sub J I := fun _ e => ((ej _).mp e).1
  obtain ⟨_,b,_,res,⟨B⟩⟩ := A.restriction_data z.rounds d.cover sj
  refine ⟨i,J,b,g,fun j => (ej j).trans ⟨And.right,fun e => ⟨e.symm ▸ hi,e⟩⟩,funG,B,?_,?_⟩
  · apply A.row_marginal B sj res (i:=i)
      (fun u => ∀ v, z.ops.App g u v → ¬ z.ops.App L u v) (by zf_form)
    apply z.model.row_ae_mono tab
    intro w marks u iu v uv le
    have ni : ¬ z.ops.E i F := fun e => ((ef _).mp e).2 rfl
    have read := (z.model.hybrid_spec F x (A.draws.eval w) i u).mpr (.inr ⟨ni,iu⟩)
    exact nc ((marks ⟨i,hi⟩).mpr ⟨u,v,read,(eg _ _ _ iu).mp uv,le⟩)
  · intro v hv
    apply A.row_marginal B sj res (i:=i) (fun u => ¬ z.ops.App g u v) (by zf_form)
    exact z.model.row_ae_mono (dif v hv) fun _ miss _ iu uv => miss ((eg _ _ _ iu).mp uv)

theorem row_alternatives (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (bad : A.RowFailure L) : A.NoHead ∨ z.model.SoloFailure D q L := by
  obtain ⟨G,C,fg,sc,inc,bad⟩ := bad
  by_cases cap : ∃ n F, E n z.ops.N ∧ z.ops.Sub F I ∧ z.ops.Sub F n ∧ A.Stable G F
  · obtain ⟨n,F,hn,sf,bd,fix⟩ := cap
    have cf := z.row_contains d A fg sc inc sf fix
    obtain ⟨r,ir⟩ := z.model.room_sub (show z.ops.Sub C n from fun _ e => bd _ (cf _ e))
    have fin : z.ops.Finite C := ⟨n,r,hn,ir⟩
    right
    apply Classical.byContradiction
    intro no
    have st := z.row_trim d A sf cf hn bd fix (by
      intro i fi nc H eh
      exact Classical.byContradiction fun fail =>
        no (z.row_solo d A fg inc (sf _ fi) nc eh fail))
    exact (bad.resolve_left (fun p => p fin)) (z.row_const d A fg sc st)
  · exact .inl ⟨G,fg,fun n hn F sf bd => z.row_escape d A fg sf
      (fun fix => cap ⟨n,F,hn,sf,bd,fix⟩)⟩

end ZFAD
end IU872.ZF

