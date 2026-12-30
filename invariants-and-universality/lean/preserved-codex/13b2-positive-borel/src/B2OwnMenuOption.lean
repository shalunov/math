import B2OwnMenuGround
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


variable {D₀ D₁ S₁ S₂ : V.obj}

def optionRule (V : ZFCModel.{0}) (D : V.obj) (t : Nat → V.obj)
    (δ ρ K L c q Z₀ S₂ : V.obj) :=
  ∀ a m, V.atPair S₂ a m →
    ∀ r, V.mem r D → ∀ u, V.mem u D → a = V.ordered r u →
    ∃ ν, V.mem ν δ ∧ V.mem ρ ν ∧ ∃ μ, V.mem μ ν ∧ ∃ Y, V.mem Y D ∧ r = V.ordered μ Y ∧
    ∃ p, V.mem p (t 0) ∧ ∃ k, V.mem k (t 0) ∧ ∃ n, V.mem n (t 0) ∧
    ∃ v, V.mem v D ∧ ∃ N, V.mem N D ∧ proposedWord V D t c m ν p k n u v N ∧
    V.atPair N q Z₀ ∧
    ∃ f, V.mem f D ∧ ∃ w, V.mem w D ∧ ∃ α, V.mem α D ∧
    ∃ l, V.mem l D ∧ ∃ e, V.mem e D ∧
    V.sub f w ∧ l = V.ordered f r ∧ e = V.ordered w m ∧ V.atPair L l α ∧ V.atPair K e α

theorem optionRule.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun D s => optionRule V D (fun i => s (i+8))
      (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)) := by
  unfold optionRule
  apply relativeTicket.eachEdge
  iterate 2 apply relativeTicket.each
  apply relativeTicket.imp
  · apply relativeTicket.pair
  apply relativeTicket.hit
  apply relativeTicket.both
  · apply relativeTicket.mem
  apply relativeTicket.hit
  apply relativeTicket.some
  apply relativeTicket.both
  · apply relativeTicket.pair
  iterate 3 apply relativeTicket.hit
  iterate 2 apply relativeTicket.some
  apply relativeTicket.both
  · exact proposedWord.ticket V (fun i => i+20) 16 10 7 4 3 2 8 1 0
  repeat' first | apply relativeTicket.atPair | apply relativeTicket.some |
    apply relativeTicket.both | apply relativeTicket.sub |
    apply relativeTicket.pair

end IU13B2.Dyadic.InternalTree.Loom
