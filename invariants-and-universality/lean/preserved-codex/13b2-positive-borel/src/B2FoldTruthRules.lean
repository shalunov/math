import B2FoldTruthCut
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


def foldAtom (V : ZFCModel.{0}) (b : Bool) (n U W H : V.obj) :=
  ∀ i, V.mem i n → ∀ j, V.mem j n → ∃ D E, V.atPair H D E ∧
    innerCut V (innerAtom V b) U i j U D ∧ innerCut V (innerAtom V b) W i j W E

def foldClosed (V : ZFCModel.{0}) (n U W H : V.obj) :=
  foldAtom V true n U W H ∧ foldAtom V false n U W H ∧
  (∀ D E, V.atPair H D E → V.sub D U ∧ V.sub E W) ∧
  (∀ D E, V.atPair H D E → ∃ P Q, V.atPair H P Q ∧
    innerCut V (innerMinus V) U D U U P ∧ innerCut V (innerMinus V) W E W W Q) ∧
  (∀ D E, V.atPair H D E → ∀ P Q, V.atPair H P Q → ∃ L R, V.atPair H L R ∧
    innerCut V (innerAnd V) D P D D L ∧ innerCut V (innerAnd V) E Q E E R) ∧
  (∀ i, V.mem i n → ∀ D E, V.atPair H D E → ∃ P Q, V.atPair H P Q ∧
    innerCut V (innerProj V) U D n i P ∧ innerCut V (innerProj V) W E n i Q)

theorem foldAtom.ticket (V : ZFCModel.{0}) (b : Bool) (n U W H : Nat) :
    relativeTicket V (fun _ s => foldAtom V b (s n) (s U) (s W) (s H)) := by
  unfold foldAtom
  repeat' first | apply relativeTicket.inside | apply relativeTicket.anyEdge |
    apply innerCut.ticket (innerAtom.ticket V b) | apply relativeTicket.both

theorem foldClosed.ticket (V : ZFCModel.{0}) (n U W H : Nat) :
    relativeTicket V (fun _ s => foldClosed V (s n) (s U) (s W) (s H)) := by
  unfold foldClosed
  repeat' first | apply foldAtom.ticket | apply relativeTicket.inside | apply relativeTicket.eachEdge |
    apply relativeTicket.anyEdge | 
    apply innerCut.ticket (innerMinus.ticket V) | apply innerCut.ticket (innerAnd.ticket V) |
    apply innerCut.ticket (innerProj.ticket V) | apply relativeTicket.both | apply relativeTicket.mem

end IU13B2.Dyadic.InternalTree.Loom
