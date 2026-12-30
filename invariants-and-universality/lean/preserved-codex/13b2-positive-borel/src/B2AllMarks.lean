import B2SecondTail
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

def allLiteralTails (V : ZFCModel.{0}) :=
  ∀ A γ, V.Ordinal γ → V.sub A γ →
    ∃ J, forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) γ

theorem hasMarkedTails.firstExtension (h : hasMarkedTails V)
    (M : Presentation O) (g : Generic O S) : allLiteralTails (extension M g) := by
  intro A γ o b
  obtain ⟨_,_,_,_,_,_,_,_,r⟩ := preserve_arbitrary_mark h M g A γ o b
  exact ⟨_,r.literal⟩

structure iteratedMark (M : Presentation O) (g : Generic O S)
    (A γ : (extension M g).obj) (B α β T k : V.obj) (J : V.obj → Prop)
    (Q H : (extension M g).obj) : Prop where
  ord : (extension M g).Ordinal γ
  bounded : (extension M g).sub A γ
  syntaxData : ∃ (L : Lexicon (extension M g)) (d : Formula),
    marksWithGames M g A (L.pack A) B α β T Q H ∧
    ∀ z, insidePredicate (extension M g).mem (sharpMarkedGenericImage M g B) (L.pack A) d z ↔
      sharpLiteralConstructible (extension M g) A z
  prior : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β
  bound : V.Ordinal k
  image : forcingTail (extension M g) (sharpMarkedGenericImage M g B)
    (checkedTail M g J k) (packetValue M g T) γ
  literal : forcingTail (extension M g) (sharpLiteralConstructible (extension M g) A)
    (checkedTail M g J k) (fun z => z = A) γ

theorem allLiteralTails.exactNext (h : allLiteralTails V) (M : Presentation O)
    (g : Generic O S) (A γ : (extension M g).obj) (o : (extension M g).Ordinal γ)
    (m : (extension M g).sub A γ) :
    ∃ B α β T k J Q H, iteratedMark M g A γ B α β T k J Q H := by
  obtain ⟨L⟩ := lexicon_exists (extension M g)
  obtain ⟨B,α,β,T,Q,H,d,r,w⟩ := lexicon_interpretation M g A L
  obtain ⟨_,_,_,_,_,_,_,p⟩ := r.1.data
  obtain ⟨J,l⟩ := h B β p.addresses.ord p.bounded
  obtain ⟨k,b,t⟩ := l.liftAgain p g o
  exact ⟨B,α,β,T,k,J,Q,H,o,m,⟨L,d,r,w⟩,l,b,t,t.literal r.1.right r.1.left o m d w⟩

theorem allLiteralTails.push (h : allLiteralTails V) (M : Presentation O)
    (g : Generic O S) : allLiteralTails (extension M g) := by
  intro A γ o m
  obtain ⟨_,_,_,_,_,_,_,_,t⟩ := h.exactNext M g A γ o m
  exact ⟨_,t.literal⟩

theorem allLiteralTails.everySet (h : allLiteralTails V) (x : V.obj) :
    ∃ α X Y β f B T u J, Marked V α X Y β f B T u x ∧ sharpLiteralConstructible V B x ∧
      forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β := by
  obtain ⟨α,X,Y,β,f,B,T,u,r⟩ := encode_root V x
  obtain ⟨J,j⟩ := h _ _ r.addresses.ord r.bounded
  exact ⟨α,X,Y,β,f,B,T,u,J,r,(sharp_marked_actual_packet_in r).1,j⟩

end IU13B2.Dyadic.InternalTree.Loom
