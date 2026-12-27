import MarkMatching

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {D q L b f g W F x t u : V}
set_option maxHeartbeats 1800000

/-- Read the degree at an actual joined input. -/
theorem marked_join_degree (d : h.Degrees D q L) (a : h.SingleReading D q L b f g W F)
    (hx : M.E x h.tape) (ht : M.E t h.tape) (bt : M.Flattens b x t) :
    M.App q t u ↔ M.App f x u := by
  obtain ⟨v,_,xv,_⟩ := a.input.2 _ hx
  obtain ⟨s,bs,sv⟩ := a.joins _ _ xv
  obtain rfl := h.flat_unique (h.tape_sub _ ht) (h.tape_sub _ ((d.classes _ _).mp sv).1) bt bs
  exact ⟨fun e => h.app_unique d.cover.1 sv e ▸ xv,
         fun e => h.app_unique a.input xv e ▸ sv⟩

/-- The two law tests on the original internal graph, without
any selected output representative or any assumption on the marks. -/
theorem marked_slice_tests (d : h.Degrees D q L) (a : h.SingleReading D q L b f g W F) :
    (∀ v, ¬ h.TapeFull (fun x => ∃ t u,
        M.E t h.tape ∧ M.Flattens b x t ∧ M.App q t u ∧ M.App g u v)) ∧
    h.TapeFull (fun x => ∀ t u v, M.E t h.tape → M.Flattens b x t →
      M.App q t u → M.App g u v → ¬ M.App L u v) := by
  constructor
  · intro v all
    obtain ⟨_,_,_,_,_,_,_,uv⟩ := h.mark_full_point all
    have full := h.mark_full_meet all (a.diffuse _ (h.app_mem a.output uv).2)
    obtain ⟨x,hx,⟨t,u,ht,bt,tu,gu⟩,avoid⟩ := h.mark_full_point full
    exact avoid u ((h.marked_join_degree d a hx ht bt).mp tu) gu
  · intro k hk
    obtain ⟨O,cap,ok,_⟩ := a.regular.pieces k hk
    refine ⟨O,cap,?_⟩
    intro x hx out t u v ht bt tu gu
    obtain ⟨w,_,xw,_⟩ := a.regular.ff.2 _ (ok _ hx out)
    obtain ⟨u',v',xu',uv',miss,_⟩ := a.exact_list _ _ xw
    obtain rfl := h.app_unique a.input ((h.marked_join_degree d a hx ht bt).mp tu) xu'
    obtain rfl := h.app_unique a.output gu uv'
    exact miss

theorem marked_gap_slice (d : h.Degrees D q L) (a : h.MarkGap D q L) :
    ∃ b g, M.E b h.tape ∧ M.IsFun g D D ∧
    (∀ v, ¬ h.TapeFull (fun x => ∃ t u,
        M.E t h.tape ∧ M.Flattens b x t ∧ M.App q t u ∧ M.App g u v)) ∧
    h.TapeFull (fun x => ∀ t u v, M.E t h.tape → M.Flattens b x t →
      M.App q t u → M.App g u v → ¬ M.App L u v) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,s,_⟩ := a
  exact ⟨_,_,s.base,s.output,h.marked_slice_tests d s⟩
end IU872.ZF.Ops.Model
