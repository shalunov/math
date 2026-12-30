import B2HighCountable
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

def highCard (V : ZFCModel.{0}) (w κ : V.obj) :=
  V.Card κ ∧ V.mem w κ ∧ V.Cofinality κ κ ∧ LimitSize V κ

theorem highCard.form (w κ : Nat) :
    sharpEMUniform (fun V s => highCard V (s w) (s κ)) :=
  sharpEMUniform.both (cardinal_form _)
    (sharpEMUniform.both (sharpEMUniform.atom _ _)
      (sharpEMUniform.both (cofinal_form _ _) (limit_form _)))

theorem highCard.read : highCard V V.omega κ ↔ Inaccessible V κ :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl limit_size))

def highPremise (b : Bool) (V : ZFCModel.{0}) (w m : V.obj) :=
  ∃ δ κ, CodedWoodin V w δ ∧ V.mem δ κ ∧ highCard V w κ ∧
    (if b then highLarge V w κ else highFirst V w m κ)

theorem highPremise.form (b : Bool) (w m : Nat) :
    sharpEMUniform (fun V s => highPremise b V (s w) (s m)) := by
  unfold highPremise
  apply sharpEMUniform.some
  apply sharpEMUniform.some
  apply sharpEMUniform.both (woodin_form _ _)
  apply sharpEMUniform.both (sharpEMUniform.atom _ _)
  apply sharpEMUniform.both (highCard.form _ _)
  cases b
  · exact highFirst.form _ _ _
  exact highLarge.form _ _

theorem highPremise.read (b : Bool) :
    highPremise b V V.omega V.omegaOne ↔ ∃ δ κ, Woodin V δ ∧ V.mem δ κ ∧ Inaccessible V κ ∧
      (if b then sizeKappaGood V κ else omegaOneGood V κ) := by
  refine exists_congr fun _ => exists_congr fun κ => and_congr woodin_code
    (and_congr Iff.rfl ?_)
  rw [highCard.read]
  apply and_congr_right
  intro a
  cases b
  · exact highFirst.read a.1.1
  exact highLarge.read a.1.1

end IU13B2.Dyadic.InternalTree.Loom
