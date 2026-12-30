import B2IndexedSupply
import B2LosingTables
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

/-- Pull a single final mark through one presentation, retaining the
source ordinal and code *before* choosing any good-indiscernible data. -/
theorem single_mark (M : Presentation O) (g : Generic O S)
    {A γ : (extension M g).obj} (o : (extension M g).Ordinal γ)
    (a : (extension M g).sub A γ) :
    ∃ B β, V.Ordinal β ∧ V.sub B β ∧ ∃ α T Q H,
      ∀ J, forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β →
        ∃ k, iteratedMark M g A γ B α β T k J Q H := by
  obtain ⟨L⟩ := lexicon_exists (extension M g)
  obtain ⟨B,α,β,T,Q,H,d,r,w⟩ := lexicon_interpretation M g A L
  obtain ⟨_,_,_,_,_,_,_,p⟩ := r.1.data
  refine ⟨B,β,p.addresses.ord,p.bounded,α,T,Q,H,?_⟩
  intro J h
  obtain ⟨k,b,t⟩ := h.liftAgain p g o
  exact ⟨k,o,a,⟨L,d,r,w⟩,h,b,t,t.literal r.1.right r.1.left o a d w⟩

variable {O' : IU11121.Forcing.Order (extension M g).toSets}
variable {S' : Set (extension M g).obj}

/-- The intermediate mark B, and its literal tail supplied by the
first lift, are exactly the ground mark and prior tail of the second. -/
def stackedMark (M : Presentation O) (g : Generic O S)
    {Ω : IU11121.Forcing.Order (extension M g).toSets} {G : Set (extension M g).obj}
    (N : Presentation Ω) (h : Generic Ω G) (D b : V.obj) (J : V.obj → Prop)
    (x : (extension N h).obj) :=
  let E := extension N h
  ∃ a Y R γ f A U v B α β T k Q H c F u W Z,
    Marked E a Y R γ f A U v x ∧ sharpLiteralConstructible E A x ∧
    preservedInput M g B β D c b F u J W Z ∧
    iteratedMark N h A γ B α β T k (checkedTail M g J u) Q H

end IU13B2.Dyadic.InternalTree.Loom
