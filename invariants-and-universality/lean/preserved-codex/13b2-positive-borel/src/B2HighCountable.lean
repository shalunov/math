import B2HighGoodSet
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

def highBlock (V : ZFCModel.{0}) (m J f : V.obj) :=
  V.Map f m J ∧ (∀ y, V.mem y J → ∃ x, V.mem x m ∧ V.atPair f x y) ∧
    highIncreasing V m f

theorem highBlock.form (m J f : Nat) :
    sharpEMUniform (fun V s => highBlock V (s m) (s J) (s f)) := by
  unfold highBlock
  repeat first
    | apply highIncreasing.form
    | apply sharpEMUniform.graph
    | apply sharpEMUniform.atom
    | apply sharpEMUniform.atPair
    | apply sharpEMUniform.both
    | apply sharpEMUniform.some
    | apply sharpEMUniform.imp
    | apply sharpEMUniform.every

theorem highBlock.read : highBlock V m J f ↔ orderedBlock V m J f := by
  apply and_congr_right
  intro h
  refine and_congr ?_ (highIncreasing.read h)
  constructor
  · intro p y j
    obtain ⟨x,t,r⟩ := p y j
    exact ⟨x,t,map_at h r⟩
  intro p y j
  obtain ⟨x,t,rfl⟩ := p y j
  exact ⟨x,t,(h.2 x t).2⟩

def highFirst (V : ZFCModel.{0}) (w m κ : V.obj) :=
  ∀ B, V.sub B κ → ∃ X J f, highGood V w κ B X J ∧ highBlock V m J f

theorem highFirst.form (w m κ : Nat) :
    sharpEMUniform (fun V s => highFirst V (s w) (s m) (s κ)) := by
  unfold highFirst
  repeat first
    | apply highGood.form
    | apply highBlock.form
    | apply sharpEMUniform.sub
    | apply sharpEMUniform.both
    | apply sharpEMUniform.imp
    | apply sharpEMUniform.some
    | apply sharpEMUniform.every

theorem highFirst.read (o : V.Ordinal κ) :
    highFirst V V.omega V.omegaOne κ ↔ omegaOneGood V κ :=
  forall_congr' fun _ => imp_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr (highGood.read o) highBlock.read

end IU13B2.Dyadic.InternalTree.Loom
