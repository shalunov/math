import B2EarlierCollapse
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


def earlierContract (V : ZFCModel.{0}) (Q k ℓ B f T i : V.obj) :=
  V.atPair f Q T ∧ V.isTrans T ∧ V.Map i Q T ∧
  (∀ x y, V.atPair i x y → V.atPair f x y) ∧
  (∀ x, V.mem x k → V.atPair i x x) ∧
    ∃ y, V.atPair i k y ∧ V.mem y B ∧ V.sub ℓ y

theorem earlierContract.ticket (V : ZFCModel.{0}) (a b c d e f g : Nat) :
    relativeTicket V (fun _ s => earlierContract V (s a) (s b) (s c) (s d) (s e) (s f) (s g)) := by
  unfold earlierContract Sets.isTrans
  repeat' first | apply relativeTicket.map | apply relativeTicket.atPair |
    apply relativeTicket.sub | apply relativeTicket.both | apply relativeTicket.eachEdge |
    apply relativeTicket.output | apply relativeTicket.mem | apply relativeTicket.inside

def earlierAttempt (V : ZFCModel.{0}) (X w Q k ℓ P : V.obj) :=
  ∃ B f, V.atPair P B f ∧
  ∃ T, V.mem T X ∧ ∃ i, V.mem i X ∧ earlierContract V Q k ℓ B f T i ∧
  ∃ I, V.mem I X ∧ ∃ K, V.mem K X ∧ ∃ Z, V.mem Z X ∧ ∃ R, V.mem R X ∧
  ∃ E, V.mem E X ∧ ∃ F, V.mem F X ∧ ∃ W, V.mem W X ∧ ∃ q, V.mem q X ∧
    earlierStock V w Q k ℓ I K Z R E F ∧
    subtreeQuotient V Q T i I K E F W q ∧ subtreeRead V Q T i I

theorem earlierAttempt.ticket (V : ZFCModel.{0}) (w a k l p : Nat) :
    relativeTicket V (fun X s => earlierAttempt V X (s w) (s a) (s k) (s l) (s p)) := by
  unfold earlierAttempt
  apply relativeTicket.anyEdge
  apply relativeTicket.some
  apply relativeTicket.some
  apply relativeTicket.both
  · apply earlierContract.ticket
  iterate 8 apply relativeTicket.some
  apply relativeTicket.both
  · apply earlierStock.ticket
  apply relativeTicket.both
  · apply subtreeQuotient.formula
  apply subtreeRead.formula

end IU13B2.Dyadic.InternalTree.Loom
