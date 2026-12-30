import SharpActualEMTailClosed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {A γ : V.obj} {J : V.obj → Prop}

/-- Keep the original points of a ground tail already above the mark.
The parser may use any predicate parameter, since the ordinary rows
are uniform in that parameter. -/
theorem sharp_actual_em_ground_forcing (og : V.Ordinal γ) (ag : V.sub A γ)
    (h : groundGood V A J) (above : ∀ i, J i → V.mem γ i) :
    forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) γ := by
  refine ⟨fun i ji => ⟨h.ord i ji,above i ji⟩,h.blocks,h.good,?_⟩
  intro i ji
  have oi := h.ord i ji
  have gi := above i ji
  have lim := h.limits i ji
  obtain ⟨U,level,elem⟩ := h.cuts i ji lim (fun x xa => oi.1 _ gi _ (ag x xa))
  have sg : V.mem (V.succ γ) i := (sharp_em_succ_le og oi gi).resolve_left
    (fun eq => lim ⟨γ,gi,eq.symm⟩)
  have asg : V.sub A (V.succ γ) := fun x xa => (V.mem_succ _ _).mpr (.inl (ag x xa))
  obtain ⟨tr,au,_,seg⟩ := sharp_actual_em_history_mark asg oi sg level
  refine ⟨U,⟨tr,fun _ e => e.symm ▸ au,seg,elem⟩,?_⟩
  intro Par
  obtain ⟨P,G,_,_,syn,_,stock,_,_⟩ := sharp_native_parser_frame V U Par
  have frame : sharpEMTicketFrame V Par U G.C G.E G.S := ⟨G,P,syn,stock,rfl,rfl,rfl⟩
  refine ⟨P,G,syn,stock,fun a _ => actual_type_section V G.C G.S a,?_⟩
  intro φ
  obtain ⟨c,row⟩ := sharp_actual_em_uniform_ordinary_row V 0 φ
  obtain ⟨cc,read⟩ := row _ _ _ _ _ frame
  exact ⟨c,cc,fun a am => (read a am).trans
    (elem.2 _ (fun n => (am.2 _ (sharp_tag_natural V n)).1) φ)⟩

end IU13B2.Dyadic.InternalTree.Loom
