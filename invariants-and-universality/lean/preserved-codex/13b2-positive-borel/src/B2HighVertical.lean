import B2HighHorizontal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {κ δ i j n m J E G d e w z : V.obj}

def highVertical (V : ZFCModel.{0}) (B X i : V.obj) :=
  ∃ A Y O, (∀ a, V.mem a A ↔ V.mem a B ∧ V.mem a i) ∧
    (V.Ordinal i ∧ sharpEMCanonicalAt V A i Y O) ∧ V.sub Y X ∧
    ∀ C E S D F T, sharpEMTicketFrame V A Y C E S → sharpEMTicketFrame V B X D F T →
      ∀ c, V.mem c C → V.mem c D → ∀ g, V.mem g E → (V.atPair S c g ↔ V.atPair T c g)

theorem highVertical.form (B X i : Nat) :
    sharpEMUniform (fun V s => highVertical V (s B) (s X) (s i)) := by
  unfold highVertical
  repeat first
    | apply sharpEMUniform.canonicalAt
    | apply sharpEMUniform.uni_em_ticket_frame_def
    | apply sharpEMUniform.sub
    | apply sharpEMUniform.atPair
    | apply sharpEMUniform.atom
    | apply sharpEMUniform.iff
    | apply sharpEMUniform.both
    | apply sharpEMUniform.imp
    | apply sharpEMUniform.some
    | apply sharpEMUniform.every

theorem highVertical.read (o : V.Ordinal i) : highVertical V B X i ↔ markedCut V B X i := by
  constructor
  · rintro ⟨A,Y,O,h,⟨_,k⟩,x,p⟩
    refine ⟨A,Y,h,sharp_actual_em_order_last k,x,?_⟩
    intro s t u v c a b g m
    exact p _ _ _ _ _ _ u.ticket v.ticket c a b g ((u.2 _).mpr m)
  rintro ⟨A,Y,h,k,x,p⟩
  obtain ⟨O,e,_⟩ := sharp_actual_em_canonical_at o k
  refine ⟨A,Y,O,h,⟨o,e⟩,x,?_⟩
  intro C E S D F T us ut c a b g m
  obtain ⟨s,P,q,z,rfl,rfl,rfl⟩ := us
  obtain ⟨t,R,r,v,rfl,rfl,rfl⟩ := ut
  exact p _ _ ⟨⟨P,q⟩,z⟩ ⟨⟨R,r⟩,v⟩ c a b g ((z _).mp m)

end IU13B2.Dyadic.InternalTree.Loom
