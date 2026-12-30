import B2HighPremise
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

theorem highPremise.hull (V : ZFCModel.{0}) (b : Bool) :
    highPremise b (Cross.hull V) (Cross.hull V).omega (Cross.hull V).omegaOne ↔
      highPremise b V V.omega V.omegaOne := by
  obtain ⟨p,q⟩ := highPremise.form b 0 1
  let W := Cross.hull V
  let s : Nat → W.obj := push W.omega (W.env W.omegaOne)
  exact (q W s).symm.trans (((Cross.hullMap V).elementary p s).trans (q V _))

theorem sizeKappaGood.countable_hull (h : sizeKappaGood V κ)
    (w : Woodin V δ) (d : V.mem δ κ) (a : Inaccessible V κ) :
    let W := Cross.hull V
    ∃ δ κ, Woodin W δ ∧ W.mem δ κ ∧ Inaccessible W κ ∧ sizeKappaGood W κ :=
  (highPremise.read true).mp ((highPremise.hull V true).mpr
    ((highPremise.read true).mpr ⟨δ,κ,w,d,a,h⟩))

theorem omegaOneGood.countable_hull (h : omegaOneGood V κ)
    (w : Woodin V δ) (d : V.mem δ κ) (a : Inaccessible V κ) :
    let W := Cross.hull V
    ∃ δ κ, Woodin W δ ∧ W.mem δ κ ∧ Inaccessible W κ ∧ omegaOneGood W κ :=
  (highPremise.read false).mp ((highPremise.hull V false).mpr
    ((highPremise.read false).mpr ⟨δ,κ,w,d,a,h⟩))

end IU13B2.Dyadic.InternalTree.Loom
