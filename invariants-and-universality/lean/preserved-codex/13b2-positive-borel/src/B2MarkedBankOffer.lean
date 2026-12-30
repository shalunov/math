import B2MarkedBankFrame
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


def testedOffer (V : ZFCModel.{0}) (X w Q k ℓ Y c z : V.obj) :=
  ∃ T, V.mem T X ∧ V.isTrans T ∧ sharedRank V Q T ℓ ∧ widthClosed V X w T ∧
  ∃ i, V.mem i X ∧ foldTruth V X w Q T i ∧ (∀ x, V.mem x k → V.atPair i x x) ∧
    (∃ z, V.atPair i k z ∧ V.sub ℓ z) ∧
  ∃ I, V.mem I X ∧ ∃ K, V.mem K X ∧ ∃ Z, V.mem Z X ∧ ∃ R, V.mem R X ∧
  ∃ E, V.mem E X ∧ ∃ F, V.mem F X ∧ ∃ W, V.mem W X ∧ ∃ q, V.mem q X ∧
    earlierStock V w Q k ℓ I K Z R E F ∧
    subtreeQuotient V Q T i I K E F W q ∧ subtreeRead V Q T i I ∧
    returnSlice V X Q k ℓ T i I K E F W q ∧ seedReading V i I E ∧ seedReading V i R F ∧
    (∃ Y₁, V.atPair i Y Y₁ ∧ V.atPair Y₁ c z) ∧
    ∃ D, V.atPair i K D ∧ V.sub I D

theorem testedOffer.ticket (V : ZFCModel.{0}) (w a k l y c z : Nat) :
    relativeTicket V (fun X s => testedOffer V X (s w) (s a) (s k) (s l) (s y) (s c) (s z)) := by
  unfold testedOffer Sets.isTrans
  repeat' first | apply sharedRank.ticket | apply widthClosed.ticket | apply foldTruth.ticket |
    apply earlierStock.ticket | apply subtreeQuotient.formula | apply subtreeRead.formula |
    apply returnSlice.ticket | apply seedReading.ticket | apply relativeTicket.atPair |
    apply relativeTicket.sub | apply relativeTicket.both | apply relativeTicket.output |
    apply relativeTicket.some | apply relativeTicket.inside

end IU13B2.Dyadic.InternalTree.Loom
