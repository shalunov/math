import ReadLusin

namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 6000000
noncomputable section
namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {D q I a L G K F r x v t u w n m i j c k l b W Y Z B P H U C f g : V}
variable (A : h.ArrayData D q I a)
local notation "X" => M.El (h.space I D)

def SingleRow (i f : V) := M.IsFun f h.tape D ∧
  ∀ z y t u, M.App A.draw z y → M.App z i t → M.App y i u → M.App f t u

theorem row_input (sg : ∀ j, M.E j I ↔ j = i) (d : h.Degrees D q L)
    (ib : M.App a i b) :
    ∃ f, A.SingleRow i f ∧ ∀ r u, M.App f r u → ∃ t, M.Flattens b r t ∧ M.App q t u := by
  let p := fun r u => ∃ t, M.Flattens b r t ∧ M.App q t u
  have hp : M.FO (fun a : V × V => p a.1 a.2) := by
    unfold p
    apply FO.ex
    apply FO.and
    · apply FO.flattens <;> zf_form
    · zf_form
  have hb := (h.app_mem A.param ib).2
  have tot (r) (hr : M.E r h.tape) : ∃ u, M.E u D ∧ p r u ∧ ∀ v, M.E v D → p r v → v = u := by
    obtain ⟨t,ht,f⟩ := h.join_tapes hb hr
    obtain ⟨u,hu,tu,_⟩ := d.cover.1.2 _ ht
    refine ⟨u,hu,⟨t,f,tu⟩,?_⟩
    rintro v _ ⟨s,g,sv⟩
    obtain rfl := h.flat_unique (h.tape_sub _ ht) (h.tape_sub _ (h.app_mem d.cover.1 sv).1) f g
    exact h.app_unique d.cover.1 sv tu
  obtain ⟨f,ff,ef⟩ := h.function h.tape D p hp tot
  refine ⟨f,⟨ff,?_⟩,fun _ _ e => ((ef _ _).mp e).2.2⟩
  intro z y r u zy zr yu
  obtain ⟨fz,fy,draw⟩ := (A.draw_iff _ _).mp zy
  exact (ef _ _).mpr ⟨(h.app_mem fz zr).2,(h.app_mem fy yu).2,
    draw i ((sg i).mpr rfl) b r u ib zr yu⟩

theorem raw_prob (sg : ∀ j, M.E j I ↔ j = i) (row : A.SingleRow i f) (p : V → Prop) :
    (A.Prob fun y => ∀ u, M.App y.val i u → p u) ↔
      h.TapeFull (fun r => ∀ u, M.App f r u → p u) := by
  rw [h.full_one A.subset sg]
  have hi := (sg i).mpr rfl
  constructor
  · intro full
    apply h.row_ae_mono full
    intro z e r zr u ru
    obtain ⟨v,_,iv,_⟩ := (h.space_iff.mp (A.draws.eval z).property).2 _ hi
    have rv := row.2 _ _ _ _ (A.draws.rep.2 z) zr iv
    exact h.app_unique row.1 rv ru ▸ e v iv
  · intro full
    apply h.row_ae_mono full
    intro z e u iu
    obtain ⟨r,_,ir,_⟩ := (h.space_iff.mp z.property).2 _ hi
    exact e _ ir _ (row.2 _ _ _ _ (A.draws.rep.2 z) ir iu)

theorem raw_tail (sg : ∀ j, M.E j I ↔ j = i) (d : h.Degrees D q L)
    (row : A.SingleRow i f) (hr : M.E r h.tape) (ht : M.E t h.tape) (hn : M.E n M.N)
    (s : ∀ j, M.E j M.N → ¬ M.E j n → ∀ b, M.App r j b ↔ M.App t j b)
    (tu : M.App f t u) : M.App f r u := by
  obtain ⟨x,fx,xr⟩ := h.const_fun I hr
  obtain ⟨y,fy,yt⟩ := h.const_fun I ht
  obtain ⟨z,hz,xz,_⟩ := A.draws.2 _ (h.space_iff.mpr fx)
  obtain ⟨z',_,yz,_⟩ := A.draws.2 _ (h.space_iff.mpr fy)
  have eq := A.draw_tail d hn xz yz (by
    intro i hi a b xa yb
    obtain rfl := h.app_unique fx (xr _ hi) xa
    obtain rfl := h.app_unique fy (yt _ hi) yb
    exact s)
  subst z'
  have hi := (sg i).mpr rfl
  obtain ⟨v,_,iv,_⟩ := (h.space_iff.mp hz).2 _ hi
  exact h.app_unique row.1 (row.2 _ _ _ _ yz (yt _ hi) iv) tu ▸ row.2 _ _ _ _ xz (xr _ hi) iv

end Ops.Model.ArrayData
namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {D q I a L G K F J b i x v t n m r l c B H W Y Z : V}
local notation "X" => z.ops.El (z.model.space I D)

end ZFAD
end
end IU872.ZF

