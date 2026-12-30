import B2TransferRowVariation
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


def chosenVariation (V : ZFCModel.{0}) (X D n i f x y : V.obj) :=
  ∃ s, V.mem s X ∧ V.atPair f x s ∧ nativeAlter V X n s y i ∧
    ∀ z, V.mem z X → nativeAlter V X n s z i → extendsOne V D z → extendsOne V D y

def variationScheme (V : ZFCModel.{0}) (X δ D : V.obj) :=
  ∀ η, V.mem η X → V.mem η δ → ∀ A, V.mem A X → stageLevel V X η A →
    ∀ P, V.mem P X → V.mem P A → ∀ f, V.mem f X → ∀ n, V.mem n X → ∀ i, V.mem i X →
    (∀ x, V.mem x X → V.mem x P → ∃ y, V.mem y X ∧ chosenVariation V X D n i f x y) →
      ∃ g, V.mem g X ∧ nativeMap V X P g ∧
        ∀ x, V.mem x X → V.mem x P → ∃ y, V.mem y X ∧ V.atPair g x y ∧ chosenVariation V X D n i f x y

theorem pairedRelation.variation
    (h : pairedRelation V n X Y U W D E)
    (u : codes V n X U) (w : codes V n Y W) (x : V.isTrans X) (y : V.isTrans Y)
    (ox : V.sub V.omega X) (oy : V.sub V.omega Y) (nw : V.mem n V.omega) :
    paddedTest V n X Y (fun s => variationScheme V X (s 0) D)
      (fun s => variationScheme V Y (s 0) E) := by
  have mem (a b : Nat) := ((relativeTicket.mem V a b).slots x y).pad n
  have pair (a b c : Nat) := ((relativeTicket.atPair V a b c).slots x y).pad n
  have level (a b : Nat) := ((stageLevel.ticket V a b).slots x y).pad n
  have maps (a b : Nat) := ((nativeMap.ticket V a b).slots x y).pad n
  have alt (a b c d : Nat) := ((nativeAlter.ticket V a b c d).slots x y).pad n
  have read := h.evaluate u w x y ox oy nw
  unfold variationScheme chosenVariation
  repeat' first | apply mem | apply pair | apply level | apply maps | apply alt | apply read |
    apply paddedTest.each | apply paddedTest.hit | apply paddedTest.imp | apply paddedTest.and

end IU13B2.Dyadic.InternalTree.Loom
