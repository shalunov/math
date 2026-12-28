import SharpMarkedRosterIn
import SharpNewMarkedPacket
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}

theorem sharp_marked_ordered_fields {B a b : V.obj}
    (h : sharpLiteralConstructible V B (V.ordered a b)) :
    sharpLiteralConstructible V B a ∧ sharpLiteralConstructible V B b := by
  have tr := sharp_literal_constructible_transitive V B
  have hp := tr _ _ h ((V.laws.pair_spec (V.singleton a) (V.pair a b) _).mpr (.inr rfl))
  exact ⟨tr _ _ hp ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    tr _ _ hp ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

theorem sharp_marked_original_forcing_data (M : Presentation O)
    {α X R β f B T k τ ρ ξ : V.obj}
    (tape : Marked V α X R β f B T k (sharpForcingPacket M τ ρ ξ)) :
    sharpLiteralConstructible V B M.carrier ∧ sharpLiteralConstructible V B M.edges ∧
    sharpLiteralConstructible V B τ ∧ sharpLiteralConstructible V B ρ ∧
    sharpLiteralConstructible V B ξ := by
  obtain ⟨x,_,_⟩ := sharp_marked_actual_packet_in tape
  unfold sharpForcingPacket at x
  obtain ⟨a,b⟩ := sharp_marked_ordered_fields x
  obtain ⟨p,e⟩ := sharp_marked_ordered_fields a
  obtain ⟨d,h⟩ := sharp_marked_ordered_fields b
  obtain ⟨t,r⟩ := sharp_marked_ordered_fields d
  exact ⟨p,e,t,r,h⟩

def sharpMarkedGenericImage (M : Presentation O) (g : Generic O S) (B : V.obj)
    (y : (extension M g).obj) : Prop :=
  ∃ τ : V.obj, sharpLiteralConstructible V B τ ∧ g.name τ = y

theorem sharp_marked_generic_image_transitive (M : Presentation O) (g : Generic O S)
    (B : V.obj) {x y : (extension M g).obj}
    (xc : sharpMarkedGenericImage M g B x) (yx : (extension M g).mem y x) :
    sharpMarkedGenericImage M g B y := by
  obtain ⟨τ,tc,rfl⟩ := xc
  obtain ⟨b,p,_,edge,eq⟩ := (g.members y τ).mp yx
  have h := sharp_literal_constructible_transitive V B _ _ tc edge
  exact ⟨b,(sharp_marked_ordered_fields h).1,eq⟩

end IU13B2.Dyadic.InternalTree.Loom
