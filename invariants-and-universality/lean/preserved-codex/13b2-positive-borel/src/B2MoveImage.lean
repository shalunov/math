import B2MovePacket
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

def packetValue (M : Presentation O) (g : Generic O S) (T : V.obj)
    (z : (extension M g).obj) :=
  ∃ i, V.mem i T ∧ g.name i = z

theorem packetValue.down (tr : V.isTrans T) {x y : (extension M g).obj}
    (a : packetValue M g T x) (p : (extension M g).mem y x) : packetValue M g T y := by
  obtain ⟨i,h,rfl⟩ := a
  obtain ⟨j,q,_,edge,e⟩ := (g.members _ i).mp p
  exact ⟨j,(inTransFields tr (tr _ h _ edge)).1,e⟩

theorem packetValue.pair (tr : V.isTrans T) {x y : (extension M g).obj}
    (a : packetValue M g T ((extension M g).pair x y)) :
    packetValue M g T x ∧ packetValue M g T y :=
  ⟨a.down tr (((extension M g).laws.pair_spec _ _ _).mpr (.inl rfl)),
    a.down tr (((extension M g).laws.pair_spec _ _ _).mpr (.inr rfl))⟩

theorem packetValue.move {x : (extension M g).obj} (a : packetValue M g T x)
    (R : V.obj → V.obj → Prop) : movesValue M g T R x x := by
  obtain ⟨i,m,p⟩ := a
  exact .inr ⟨i,m,p,p⟩

theorem markedPacket.inside (h : markedPacket M α X Y β f B T k τ ρ ξ)
    {x : (extension M g).obj} (v : packetValue M g T x) : sharpMarkedGenericImage M g B x := by
  obtain ⟨i,d,q⟩ := v
  exact ⟨i,sharp_literal_constructible_transitive V B _ _
    (sharp_marked_actual_packet_in h).2.2 d,q⟩

theorem markedPacket.inner (h : markedPacket M α X Y β f B T k τ ρ ξ)
    (g : Generic O S) : SharpActualInnerZF (extension M g) (sharpMarkedGenericImage M g B) :=
  let w := sharp_marked_original_forcing_data M h
  sharp_marked_name_image_ZF M g w.1 w.2.1

structure captures (M : Presentation O) (g : Generic O S)
    (x y : (extension M g).obj) (B α β T : V.obj) : Prop where
  data : ∃ X Y f k τ ρ ξ, markedPacket M α X Y β f B T k τ ρ ξ
  left : packetValue M g T x
  right : packetValue M g T y
  filter : packetValue M g T (filterObj M g)

theorem capture_names (M : Presentation O) (g : Generic O S)
    (x y : (extension M g).obj) :
    ∃ τ ρ ξ, g.name τ = x ∧ g.name ρ = filterObj M g ∧ g.name ξ = y := by
  obtain ⟨τ,r⟩ := Quotient.exists_rep x
  obtain ⟨ξ,s⟩ := Quotient.exists_rep y
  obtain ⟨ρ,n⟩ := generic_label V M.carrier
  exact ⟨τ,ρ,ξ,r,label_interpretation M n g,s⟩

theorem capture_tape (M : Presentation O) (g : Generic O S)
    (x y : (extension M g).obj) (h : markedPacket M α X Y β f B T k τ ρ ξ)
    (a : g.name τ = x) (b : g.name ρ = filterObj M g) (c : g.name ξ = y) :
    captures M g x y B α β T :=
  ⟨⟨_,_,_,_,_,_,_,h⟩,⟨τ,h.fields.2.2.1,a⟩,⟨ξ,h.fields.2.2.2.2,c⟩,⟨ρ,h.fields.2.2.2.1,b⟩⟩

theorem capture_arbitrary (M : Presentation O) (g : Generic O S)
    (x y : (extension M g).obj) : ∃ B α β T, captures M g x y B α β T := by
  obtain ⟨τ,ρ,ξ,r,s,t⟩ := capture_names M g x y
  obtain ⟨α,X,Y,β,f,B,T,k,h⟩ := encode_root V (sharpForcingPacket M τ ρ ξ)
  exact ⟨_,_,_,_,capture_tape M g x y h r s t⟩

end IU13B2.Dyadic.InternalTree.Loom
