import B2DecodeMap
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



def stageDecoding (V : ZFCModel.{0}) (a E A B f : V.obj) :=
  V.sub A a ∧ V.Map f A B ∧ V.isTrans B ∧
  (∀ y, V.mem y B → ∃ x, V.mem x A ∧ V.atPair f x y) ∧
  (∀ x, V.mem x a → (∀ i, V.mem i a → V.atPair E x i → V.mem i A) → V.mem x A) ∧
  ∀ x, V.mem x A → ∀ y, V.mem y B → V.atPair f x y → ∀ z, V.mem z B →
    (V.mem z y ↔ ∃ i, V.mem i A ∧ V.atPair E x i ∧ V.atPair f i z)

theorem stageDecoding.ticket (V : ZFCModel.{0}) (a E A B f : Nat) :
    relativeTicket V (fun _ s => stageDecoding V (s a) (s E) (s A) (s B) (s f)) := by
  unfold stageDecoding IU16410.Sets.isTrans
  repeat' first | apply relativeTicket.map | apply relativeTicket.both | apply relativeTicket.inside |
    apply relativeTicket.hit | apply relativeTicket.imp |
    apply relativeTicket.iff | apply relativeTicket.atPair | apply relativeTicket.mem

def stageDecoder (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ a, V.mem a X → V.Ordinal a → ∀ E, V.mem E X →
    ∃ A, V.mem A X ∧ ∃ B, V.mem B X ∧ ∃ f, V.mem f X ∧ stageDecoding V a E A B f

theorem stageDecoder.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun X _ => stageDecoder V X) := by
  unfold stageDecoder
  apply relativeTicket.each
  apply relativeTicket.imp
  · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  apply relativeTicket.each
  iterate 3 apply relativeTicket.some
  exact stageDecoding.ticket V 4 3 2 1 0

end IU13B2.Dyadic.InternalTree.Loom
