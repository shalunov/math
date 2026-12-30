import B2OwnedBatch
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


def ownedDiagram (V : ZFCModel.{0}) (X o K b A : V.obj) :=
  ∃ B, V.mem B X ∧ ∃ p, V.mem p X ∧
    (V.Map p B A ∧ ∀ x, V.mem x B → ∀ y, V.mem y B →
      ∃ r, V.atPair p x r ∧ ∃ s, V.atPair p y s ∧
        (r = s → x = y) ∧ (V.mem r s ↔ V.mem x y)) ∧
    (∀ i, V.mem i o → ∃ z, V.atPair b i z ∧ ∃ f s, z = V.ordered f s ∧
      ∀ k y, V.atPair f k y → V.mem y B) ∧
    ∀ D, V.mem D X → V.sub D K → ∀ f, V.mem f X → V.Map f D B →
      ∃ g, V.mem g A ∧ V.Map g D A ∧
        ∀ k, V.mem k D → ∃ y, V.atPair f k y ∧ ∃ z, V.atPair g k z ∧ V.atPair p y z

theorem ownedDiagram.ticket (V : ZFCModel.{0}) (o k b a : Nat) :
    relativeTicket V (fun X s => ownedDiagram V X (s o) (s k) (s b) (s a)) := by
  unfold ownedDiagram
  repeat' first | apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.atPair |
    apply relativeTicket.mem | apply relativeTicket.eq | apply relativeTicket.output |
    apply relativeTicket.unpair | apply relativeTicket.eachEdge | apply relativeTicket.some |
    apply relativeTicket.hit | apply relativeTicket.each | apply relativeTicket.inside |
    apply relativeTicket.both | apply relativeTicket.iff | apply relativeTicket.imp

end IU13B2.Dyadic.InternalTree.Loom
