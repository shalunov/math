import Turing872

/-!
The degree order as an internal set of ordered pairs. Its inverse image on
any two tapes is exactly the relative-computation predicate.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model) {q D : V}

theorem order_from_cover (hq : M.Cover q h.tape D)
    (ker : ∀ x y d e, M.App q x d → M.App q y e → (d = e ↔ h.SameDegree x y)) :
    ∃ L, M.Sub L (h.prod D D) ∧
      ∀ x y d e, M.App q x d → M.App q y e → (M.App L d e ↔ h.TuringLe x y) := by
  let p := fun d e => ∃ x y, M.App q x d ∧ M.App q y e ∧ h.TuringLe x y
  have dec : M.FO (fun t : V × V => p t.1 t.2) := by
    unfold p
    apply FO.ex
    apply FO.ex
    apply FO.and
    · zf_form
    apply FO.and
    · zf_form
    · exact FO.subst₂ (p := h.TuringLe) h.turing_fo (.prev .last) .last
  obtain ⟨L,sL,eL⟩ := h.graph D D p dec
  refine ⟨L,sL,?_⟩
  intro x y d e xd ye
  rw [eL]
  constructor
  · rintro ⟨_,_,u,v,ud,ve,uv⟩
    have xu := ((ker x u _ _ xd ud).mp rfl).1
    have vy := ((ker v y _ _ ve ye).mp rfl).1
    exact h.turing_trans xu (h.turing_trans uv vy)
  · exact fun xy => ⟨(h.app_mem hq.1 xd).2,(h.app_mem hq.1 ye).2,x,y,xd,ye,xy⟩

theorem turing_order :
    ∃ D q L, M.Cover q h.tape D ∧ M.Sub L (h.prod D D) ∧
      (∀ x d, M.App q x d ↔ M.E x h.tape ∧
        ∀ y, M.E y d ↔ M.E y h.tape ∧ h.SameDegree x y) ∧
      (∀ x y d e, M.App q x d → M.App q y e → (d = e ↔ h.SameDegree x y)) ∧
      (∀ x y d e, M.App q x d → M.App q y e → (M.App L d e ↔ h.TuringLe x y)) := by
  obtain ⟨D,q,hq,e,ker⟩ := h.turing_cover
  obtain ⟨L,sL,eL⟩ := h.order_from_cover hq ker
  exact ⟨D,q,L,hq,sL,e,ker,eL⟩

end IU872.ZF.Ops.Model
