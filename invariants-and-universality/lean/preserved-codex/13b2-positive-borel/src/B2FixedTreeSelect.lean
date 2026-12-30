import B2FixedTreeDiagonal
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

/-- A position map and a larger label specify the smaller tuple by
    precomposition. In applications both tuples are literal graphs. -/
def fixedProjection (V : ZFCModel.{0}) (r t i : V.obj) :=
  (∀ k x, V.atPair i k x → ∃ l, V.atPair r k l ∧ V.atPair t l x) ∧
  ∀ k l, V.atPair r k l → ∀ x y, V.atPair t x y → l = x → V.atPair i k y

def fixedExtract (V : ZFCModel.{0}) (K f g r s t y : V.obj) :=
  ∃ i, V.mem i K ∧ fixedProjection V r t i ∧ ∃ u, V.atPair f i u ∧
    ∃ k, V.mem k K ∧ fixedProjection V s t k ∧ ∃ v, V.atPair g k v ∧ V.mem y u ∧ ¬ V.mem y v

def fixedChoice (V : ZFCModel.{0}) (X K f g r s p : V.obj) :=
  ∀ t y, V.atPair p t y → ∀ z, V.mem z X →
    fixedExtract V K f g r s t z → fixedExtract V K f g r s t y

def fixedSelect (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ K, V.mem K X → ∀ f, V.mem f X → ∀ g, V.mem g X →
  ∀ r, V.mem r X → ∀ s, V.mem s X →
  ∃ B, V.mem B X ∧ ∃ p, V.mem p X ∧ V.Map p K B ∧ fixedChoice V X K f g r s p

theorem fixedProjection.ticket (V : ZFCModel.{0}) (r t i : Nat) :
    relativeTicket V (fun _ s => fixedProjection V (s r) (s t) (s i)) := by
  unfold fixedProjection
  repeat' first | apply relativeTicket.both | apply relativeTicket.eachEdge |
    apply relativeTicket.output | apply relativeTicket.imp | apply relativeTicket.eq |
    apply relativeTicket.atPair

theorem fixedExtract.ticket (V : ZFCModel.{0}) (K f g r s t y : Nat) :
    relativeTicket V (fun _ u => fixedExtract V (u K) (u f) (u g) (u r) (u s) (u t) (u y)) := by
  unfold fixedExtract
  repeat' first | apply fixedProjection.ticket | apply relativeTicket.both |
    apply relativeTicket.hit | apply relativeTicket.output | apply relativeTicket.neg |
    apply relativeTicket.mem

theorem fixedChoice.ticket (V : ZFCModel.{0}) (K f g r s p : Nat) :
    relativeTicket V (fun X u => fixedChoice V X (u K) (u f) (u g) (u r) (u s) (u p)) := by
  unfold fixedChoice
  repeat' first | apply fixedExtract.ticket | apply relativeTicket.eachEdge |
    apply relativeTicket.each | apply relativeTicket.imp

theorem fixedSelect.move (h : fixedSelect V X) (e : Elementary V X Y j) (a : V.isTrans X)
    (b : V.isTrans Y) (w : V.mem V.omega X) : fixedSelect V Y := by
  have r : relativeTicket V (fun X _ => fixedSelect V X) := by
    unfold fixedSelect
    repeat' first | apply fixedChoice.ticket | apply relativeTicket.map | apply relativeTicket.both |
      apply relativeTicket.each | apply relativeTicket.some
  exact (r.move (s:=fun _ => V.omega) e a b 0 w (fun _ _ => w)).mp h

end IU13B2.Dyadic.InternalTree.Loom
