import B2RegularFoldSegment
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


theorem widthGuard.bounded (V : ZFCModel.{0}) (x w l : Nat) :
    relativeTicket V (fun _ s => widthGuard V (s x) (s w) (s l)) := by
  have z (f a b : Nat) : relativeTicket V (fun _ s => widthUp V (s f) (s a) (s b)) := by
    unfold widthUp
    repeat' first | apply relativeTicket.inside | apply relativeTicket.hit |
      apply relativeTicket.atPair | apply relativeTicket.both | apply relativeTicket.either |
      apply relativeTicket.eq | apply relativeTicket.mem
  unfold widthGuard
  repeat' first | apply relativeTicket.mem | apply relativeTicket.map |
    apply widthCode.ticket | apply z | apply relativeTicket.neg | apply relativeTicket.inside | apply relativeTicket.both |
    apply relativeTicket.imp

theorem foldTuples.bounded (V : ZFCModel.{0}) (x n a u : Nat) :
    relativeTicket V (fun _ s => foldTuples V (s x) (s n) (s a) (s u)) := by
  unfold foldTuples
  apply relativeTicket.inside
  exact (relativeTicket.mem _ _ _).iff (relativeTicket.map _ _ _ _)

theorem foldTruth.bounded (V : ZFCModel.{0}) (x w a b j : Nat) :
    relativeTicket V (fun _ s => foldTruth V (s x) (s w) (s a) (s b) (s j)) := by
  unfold foldTruth
  repeat' first | apply foldTuples.bounded | apply foldClosed.ticket | apply foldAgree.ticket |
    apply foldInj.ticket | apply relativeTicket.map | apply relativeTicket.inside |
    apply relativeTicket.hit | apply relativeTicket.both

end IU13B2.Dyadic.InternalTree.Loom
