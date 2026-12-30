import B2StrictCopyChoice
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
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


def shortChoice (V : ZFCModel.{0}) (X : V.obj) (φ : Formula) :=
  ∀ K, V.mem K X → boundedStock V X K → selectAt V X K φ ∧ packAt V X K

theorem boundedStock.below (V : ZFCModel.{0}) (x k : Nat) :
    relativeTicket V (fun _ s => boundedStock V (s x) (s k)) := by
  unfold boundedStock
  apply relativeTicket.hit
  apply relativeTicket.both
  · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  repeat' first | apply foldInj.ticket | apply relativeTicket.hit | apply relativeTicket.map | apply relativeTicket.both

theorem shortChoice.below (V : ZFCModel.{0}) (φ : Formula) (x : Nat) :
    relativeTicket V (fun _ s => shortChoice V (s x) φ) := by
  have g (x f p : Nat) :
      relativeTicket V (fun _ s => innerChosen V (s x) φ (s f) (s p)) := by
    unfold innerChosen
    repeat' first | apply innerSat.below | apply relativeTicket.eachEdge | apply relativeTicket.output |
      apply relativeTicket.inside | apply relativeTicket.imp
  have t (x K f g r s p : Nat) :
      relativeTicket V (fun _ u => fixedPack V (u x) (u K) (u f) (u g) (u r) (u s) (u p)) := by
    unfold fixedPack
    repeat' first | apply fixedBundle.ticket | apply relativeTicket.eachEdge |
      apply relativeTicket.inside | apply relativeTicket.imp
  unfold shortChoice selectAt packAt
  repeat' first | apply g | apply t | apply boundedStock.below | apply relativeTicket.imp |
    apply relativeTicket.inside | apply relativeTicket.hit | apply relativeTicket.map | apply relativeTicket.both

theorem shortChoice.ticket (V : ZFCModel.{0}) (φ : Formula) :
    relativeTicket V (fun X _ => shortChoice V X φ) := by
  have b (k : Nat) : relativeTicket V (fun X s => boundedStock V X (s k)) := by
    unfold boundedStock
    apply relativeTicket.some
    apply relativeTicket.both
    · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
    repeat' first | apply foldInj.ticket | apply relativeTicket.some | apply relativeTicket.map | apply relativeTicket.both
  unfold shortChoice selectAt packAt
  repeat' first | apply innerChosen.ticket | apply fixedPack.ticket | apply b | apply relativeTicket.imp |
    apply relativeTicket.each | apply relativeTicket.some | apply relativeTicket.map | apply relativeTicket.both

end IU13B2.Dyadic.InternalTree.Loom
