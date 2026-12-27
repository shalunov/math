import Flatten872
import Index872

/-!
The joined-row and degree-array maps, on full internal function spaces.
No enumeration of I or choice of representatives enters this direction.
-/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

def Draws (I q a z d : V) : Prop :=
  ∀ i, M.E i I → ∀ x y v, M.App a i x → M.App z i y → M.App d i v →
    ∃ t, M.Flattens x y t ∧ M.App q t v

namespace Model
variable {M} (h : M.Model) {I q D a x y z : V}

theorem join_tapes (hx : M.E x h.tape) (hy : M.E y h.tape) :
    ∃ t, M.E t h.tape ∧ M.Flattens x y t := by
  obtain ⟨t,ht,e⟩ := h.flat_exists (h.tape_sub _ hx) (h.tape_sub _ hy)
  have ft := h.space_iff.mp ht
  have bit {i v} (a : M.App t i v) : M.E v (M.succ (M.succ M.zero)) := by
    rcases h.twice_cover (h.app_mem ft a).1 with ⟨j,b⟩|⟨j,k,b,rfl⟩
    · exact (h.app_mem (h.space_iff.mp hx) (((e _ _ b).1 v).mpr a)).2
    · exact (h.app_mem (h.space_iff.mp hy) (((e _ _ b).2 v).mpr a)).2
  refine ⟨t,h.space_iff.mpr ⟨?_,?_⟩,e⟩
  · intro z hz
    obtain ⟨i,v,hi,_,rfl⟩ := ft.1 _ hz
    exact ⟨i,v,hi,bit (i := i) hz,rfl⟩
  · intro i hi
    obtain ⟨v,_,a,u⟩ := ft.2 _ hi
    exact ⟨v,bit a,a,u⟩

theorem draw_coordinate (hq : M.Cover q h.tape D) (hx : M.E x h.tape) (hy : M.E y h.tape) :
    ∃ v, M.E v D ∧ (∃ t, M.Flattens x y t ∧ M.App q t v) ∧
      ∀ w t, M.Flattens x y t → M.App q t w → w = v := by
  obtain ⟨t,ht,e⟩ := h.join_tapes hx hy
  obtain ⟨v,hv,qv,uv⟩ := hq.1.2 _ ht
  refine ⟨v,hv,⟨t,e,qv⟩,?_⟩
  intro w u eu qw
  obtain rfl := h.flat_unique (h.tape_sub _ ht) (h.tape_sub _ (h.app_mem hq.1 qw).1) e eu
  exact uv _ qw

theorem draw_row (hq : M.Cover q h.tape D) (ha : M.IsFun a I h.tape)
    (hz : M.IsFun z I h.tape) : ∃ d, M.IsFun d I D ∧ M.Draws I q a z d ∧
      ∀ b, M.IsFun b I D → M.Draws I q a z b → b = d := by
  let P := fun i v => ∃ x y t, M.App a i x ∧ M.App z i y ∧ M.Flattens x y t ∧ M.App q t v
  have dec : M.FO (fun u : V × V => P u.1 u.2) := by
    unfold P
    apply FO.ex
    apply FO.ex
    apply FO.ex
    apply FO.and
    · zf_form
    apply FO.and
    · zf_form
    apply FO.and
    · exact FO.flattens (.prev (.prev .last)) (.prev .last) .last
    · zf_form
  have tot : ∀ i, M.E i I → ∃ v, M.E v D ∧ P i v ∧ ∀ w, M.E w D → P i w → w = v := by
    intro i hi
    obtain ⟨x,hx,ax,ux⟩ := ha.2 _ hi
    obtain ⟨y,hy,zy,uy⟩ := hz.2 _ hi
    obtain ⟨v,hv,⟨t,e,qv⟩,uv⟩ := h.draw_coordinate hq hx hy
    refine ⟨v,hv,⟨x,y,t,ax,zy,e,qv⟩,?_⟩
    rintro w _ ⟨x',y',t',ax',zy',e',qw⟩
    rw [ux _ ax',uy _ zy'] at e'
    exact uv _ _ e' qw
  obtain ⟨d,fd,ed⟩ := h.function I D P dec tot
  refine ⟨d,fd,?_,?_⟩
  · intro i _ x y v ax zy dv
    obtain ⟨x',y',t,ax',zy',e,qv⟩ := ((ed _ _).mp dv).2.2
    rw [h.app_unique ha ax' ax,h.app_unique hz zy' zy] at e
    exact ⟨t,e,qv⟩
  · intro b fb db
    apply h.fun_ext fb fd
    intro i hi v bv
    obtain ⟨x,_,ax,_⟩ := ha.2 _ hi
    obtain ⟨y,_,zy,_⟩ := hz.2 _ hi
    obtain ⟨t,e,qv⟩ := db i hi _ _ _ ax zy bv
    exact (ed _ _).mpr ⟨hi,(h.app_mem fb bv).2,x,y,t,ax,zy,e,qv⟩


theorem draw_exists (hq : M.Cover q h.tape D) (ha : M.IsFun a I h.tape) :
    ∃ g, M.IsFun g (h.space I h.tape) (h.space I D) ∧
      ∀ z d, M.App g z d ↔ M.IsFun z I h.tape ∧ M.IsFun d I D ∧ M.Draws I q a z d := by
  have dec : M.FO (fun u : V × V => M.Draws I q a u.1 u.2) := by
    unfold Draws
    apply FO.all
    apply FO.imp
    · zf_form
    apply FO.all
    apply FO.all
    apply FO.all
    apply FO.imp
    · zf_form
    apply FO.imp
    · zf_form
    apply FO.imp
    · zf_form
    apply FO.ex
    apply FO.and
    · exact FO.flattens (.prev (.prev (.prev .last))) (.prev (.prev .last)) .last
    · zf_form
  obtain ⟨g,fg,eg⟩ := h.function (h.space I h.tape) (h.space I D) (M.Draws I q a) dec
    (fun z hz => by
      obtain ⟨d,fd,ed,u⟩ := h.draw_row hq ha (h.space_iff.mp hz)
      exact ⟨d,h.space_iff.mpr fd,ed,fun b hb => u b (h.space_iff.mp hb)⟩)
  refine ⟨g,fg,?_⟩
  intro z d
  rw [eg,h.space_iff,h.space_iff]

end Model
end IU872.ZF.Ops
