import B2FoldTruthBuild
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


def foldInj (V : ZFCModel.{0}) (j : V.obj) :=
  ∀ a b, V.atPair j a b → ∀ c d, V.atPair j c d → b = d → a = c

def foldTuples (V : ZFCModel.{0}) (X n A U : V.obj) :=
  ∀ f, V.mem f X → (V.mem f U ↔ V.Map f n A)

def foldAgree (V : ZFCModel.{0}) (n U W H j : V.obj) :=
  ∀ D E, V.atPair H D E → ∀ f, V.mem f U → ∀ t, V.mem t W →
    (∀ i, V.mem i n → ∃ x, V.atPair f i x ∧ ∃ y, V.atPair j x y ∧ V.atPair t i y) →
      (V.mem f D ↔ V.mem t E)

def foldTruth (V : ZFCModel.{0}) (X w A B j : V.obj) :=
  V.Map j A B ∧ foldInj V j ∧ ∀ n, V.mem n w → ∃ U, V.mem U X ∧ ∃ W, V.mem W X ∧
    ∃ H, V.mem H X ∧ foldTuples V X n A U ∧ foldTuples V X n B W ∧
      foldClosed V n U W H ∧ foldAgree V n U W H j

theorem foldInj.ticket (V : ZFCModel.{0}) (j : Nat) :
    relativeTicket V (fun _ s => foldInj V (s j)) := by
  unfold foldInj
  repeat' first | apply relativeTicket.eachEdge | apply relativeTicket.imp | apply relativeTicket.eq

theorem foldTuples.ticket (V : ZFCModel.{0}) (n a u : Nat) :
    relativeTicket V (fun X s => foldTuples V X (s n) (s a) (s u)) := by
  unfold foldTuples
  apply relativeTicket.each
  exact (relativeTicket.mem _ _ _).iff (relativeTicket.map _ _ _ _)

theorem foldAgree.ticket (V : ZFCModel.{0}) (n u w h j : Nat) :
    relativeTicket V (fun _ s => foldAgree V (s n) (s u) (s w) (s h) (s j)) := by
  unfold foldAgree
  repeat' first | apply relativeTicket.eachEdge | apply relativeTicket.inside |
    apply relativeTicket.output | apply relativeTicket.atPair | apply relativeTicket.imp |
    apply relativeTicket.iff | apply relativeTicket.mem

theorem foldTruth.ticket (V : ZFCModel.{0}) (w a b j : Nat) :
    relativeTicket V (fun X s => foldTruth V X (s w) (s a) (s b) (s j)) := by
  unfold foldTruth
  repeat' first | apply foldTuples.ticket | apply foldClosed.ticket | apply foldAgree.ticket |
    apply foldInj.ticket | apply relativeTicket.map | apply relativeTicket.inside |
    apply relativeTicket.some | apply relativeTicket.both

end IU13B2.Dyadic.InternalTree.Loom
