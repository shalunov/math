import B2FoldTruthItems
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


def foldOutput (V : ZFCModel.{0}) (X w D Z j Q k Y i π g : V.obj) :=
  V.isTrans Y ∧ V.Map i D Y ∧ foldCount V w Y i ∧ foldCount V w Y D ∧
  foldTruth V X w Y Z π ∧ V.sub Q Y ∧ (∀ x, V.mem x Q → V.atPair π x x) ∧
  V.mem k Y ∧ V.atPair π k k ∧ foldSquare V D i j π ∧
  V.Map g k Y ∧ ∀ y, V.mem y Y → ∃ x, V.mem x k ∧ V.atPair g x y

theorem foldOutput.ticket (V : ZFCModel.{0}) (w D Z j Q k Y i π g : Nat) :
    relativeTicket V (fun X s =>
      foldOutput V X (s w) (s D) (s Z) (s j) (s Q) (s k) (s Y) (s i) (s π) (s g)) := by
  unfold foldOutput Sets.isTrans
  repeat' first | apply foldCount.ticket | apply foldSquare.ticket | apply foldTruth.ticket |
    apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.both |
    apply relativeTicket.inside | apply relativeTicket.mem | apply relativeTicket.hit |
    apply relativeTicket.atPair

def foldLaw (V : ZFCModel.{0}) (X w : V.obj) :=
  ∀ k, V.mem k X → V.Ordinal k → ∀ D, V.mem D X → ∀ Z, V.mem Z X →
  ∀ j, V.mem j X → ∀ Q, V.mem Q X → foldInput V X w D Z j Q k →
  ∃ Y, V.mem Y X ∧ ∃ i, V.mem i X ∧ ∃ π, V.mem π X ∧ ∃ g, V.mem g X ∧
    foldOutput V X w D Z j Q k Y i π g

theorem foldLaw.ticket (V : ZFCModel.{0}) : relativeTicket V (fun X s => foldLaw V X (s 0)) := by
  unfold foldLaw
  apply relativeTicket.each
  apply relativeTicket.imp
  · exact relativeTicket.bounded testOrdinal (fun _ s => testOrdinal.sat s)
  repeat' first | apply foldInput.ticket | apply foldOutput.ticket | apply relativeTicket.each |
    apply relativeTicket.imp | apply relativeTicket.some

end IU13B2.Dyadic.InternalTree.Loom
