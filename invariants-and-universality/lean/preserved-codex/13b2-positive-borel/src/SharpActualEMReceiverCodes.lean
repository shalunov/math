import SharpActualEMReceiverCodePrelude
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {α X R β f B T u x : V.obj}

/-- An actual receiver address tape and the marked membership diagram of
a transitive set containing the designated object. -/
def sharpEMCodes (V : ZFCModel.{0}) (B x : V.obj) : Prop :=
  ∃ α X R β f T u, Marked V α X R β f B T u x

theorem sharp_actual_em_marked_codes (h : Marked V α X R β f B T u x) : sharpEMCodes V B x :=
  ⟨α,X,R,β,f,T,u,h⟩

theorem sharp_actual_em_codes_bounded (h : sharpEMCodes V B x) :
    ∃ β, V.Ordinal β ∧ V.sub B β := by
  obtain ⟨_,_,_,β,_,_,_,m⟩ := h
  exact ⟨β,m.addresses.ord,m.bounded⟩

/-- The diagonal bit flags precisely the positions listing x, and at
least one such position exists by the onto condition. -/
theorem sharp_actual_em_marked_diagonal (h : Marked V α X R β f B T u x) :
    (∀ i, V.mem i α → (V.mem (V.app f (V.ordered i i)) B ↔ V.app u i = x)) ∧
    ∃ i, V.mem i α ∧ V.mem (V.app f (V.ordered i i)) B ∧ V.app u i = x := by
  have read (i : V.obj) (hi : V.mem i α) :
      V.mem (V.app f (V.ordered i i)) B ↔ V.app u i = x := by
    rw [h.bit _ _ hi hi]
    exact ⟨fun e => (e.resolve_left (not_self V _)).2,fun e => .inr ⟨rfl,e⟩⟩
  obtain ⟨i,hi,ix⟩ := h.total _ h.root
  exact ⟨read,i,hi,(read _ hi).mpr ix,ix⟩

end IU13B2.Dyadic.InternalTree.Loom
