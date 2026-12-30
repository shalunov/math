import B2OwnReplyRequest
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



variable {b₁ b₂ : V.obj}

def returnStock (V : ZFCModel.{0}) (D : V.obj) (t : Nat → V.obj)
    (δ K L j c q b z₀ z₁ : V.obj) :=
  ∀ m, V.mem m D → ∀ κ, V.mem κ δ → ∀ N, V.mem N D →
  ∀ y, V.mem y D → ∀ a, V.mem a D → a = V.ordered y N → m = V.ordered κ a →
  ∀ f, V.mem f D → ∀ p, V.mem p D → p = V.ordered f m → V.atPair K p j →
  ∀ C, V.mem C D → stageLevel V D κ C →
  V.Map z₀ (t 0) C → V.Map z₁ (t 0) C → V.atPair N q z₀ →
  ∀ θ, V.mem θ δ →
  ∃ ν, V.mem ν δ ∧ V.mem θ ν ∧ V.mem κ ν ∧ ∃ Y, V.mem Y D ∧
    ∃ r, V.mem r D ∧ r = V.ordered ν Y ∧ ∃ a, V.mem a D ∧ a = V.ordered f r ∧
    V.atPair L a j ∧ V.atPair Y b z₁ ∧
    ∃ χ, V.mem χ δ ∧ ∃ z, V.mem z D ∧ lowerRequest V D t ν Y χ z ∧
      stretches V D δ (t 0) κ N c χ z

theorem returnStock.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun D s => returnStock V D (fun i => s (i+9)) (s 0) (s 1) (s 2)
      (s 3) (s 4) (s 5) (s 6) (s 7) (s 8)) := by
  unfold returnStock
  repeat' first | exact lowerRequest.ticket V (fun i => i+24) 5 4 1 0 |
    apply stageLevel.ticket | apply relativeTicket.map | apply relativeTicket.atPair |
    apply stretches.ticket | apply relativeTicket.each | apply relativeTicket.inside |
    apply relativeTicket.some | apply relativeTicket.hit | apply relativeTicket.both |
    apply relativeTicket.imp | apply relativeTicket.pair | apply relativeTicket.mem


end IU13B2.Dyadic.InternalTree.Loom
