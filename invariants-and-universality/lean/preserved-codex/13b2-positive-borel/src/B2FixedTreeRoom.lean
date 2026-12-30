import B2FixedTreeExtends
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

def fixedRoom (V : ZFCModel.{0}) (X w z I E J π Q D : V.obj) : Prop :=
  ∀ x, V.mem x X → (V.mem x D ↔ ActualAttemptNode V w z I E J π Q x)

theorem fixedRoom.image (h : fixedRoom V X w z I E J π Q D)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (wx : V.mem w X) (zx : V.mem z X) (ix : V.mem I X) (ex : V.mem E X)
    (jx : V.mem J X) (px : V.mem π X) (qx : V.mem Q X) (dx : V.mem D X) :
    fixedRoom V Y (V.app j w) (V.app j z) (V.app j I) (V.app j E) (V.app j J)
      (V.app j π) (V.app j Q) (V.app j D) := by
  have b : relativeTicket V (fun X s => fixedRoom V X (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)) := by
    unfold fixedRoom
    apply relativeTicket.each
    apply relativeTicket.iff
    · apply relativeTicket.mem
    apply fixedNodeTicket
  let s := push w (push z (push I (push E (push J (push π (push Q (fun _ => D)))))))
  have ok : ∀ i, V.mem (s i) X := by
    rintro (_|_|_|_|_|_|_|i)
    · exact wx
    · exact zx
    · exact ix
    · exact ex
    · exact jx
    · exact px
    · exact qx
    exact dx
  exact (b.move (s:=s) e tx ty 8 wx (fun i _ => ok i)).mp h

def fixedOrder (V : ZFCModel.{0}) (D Z : V.obj) : Prop :=
  ∀ x, V.mem x D → ∀ y, V.mem y D → (V.atPair Z x y ↔ ActualAttemptExtends V x y)

theorem fixedOrder.image (h : fixedOrder V D Z)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (dx : V.mem D X) (zx : V.mem Z X) : fixedOrder V (V.app j D) (V.app j Z) := by
  have b : relativeTicket V (fun _ s => fixedOrder V (s 0) (s 1)) := by
    unfold fixedOrder
    apply relativeTicket.inside
    apply relativeTicket.inside
    apply relativeTicket.iff
    · apply relativeTicket.atPair
    apply fixedExtendsTicket
  have ok : ∀ i, V.mem (push D (fun _ => Z) i) X := by
    rintro (_|i)
    · exact dx
    exact zx
  exact (b.move (s:=push D (fun _ => Z)) e tx ty 2 dx (fun i _ => ok i)).mp h

def fixedDecrease (V : ZFCModel.{0}) (Z r : V.obj) : Prop :=
  ∀ x u, V.atPair r x u → ∀ y v, V.atPair r y v → V.atPair Z x y → V.mem u v

theorem fixedDecrease.image (h : fixedDecrease V Z r)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (zx : V.mem Z X) (rx : V.mem r X) : fixedDecrease V (V.app j Z) (V.app j r) := by
  have b : relativeTicket V (fun _ s => fixedDecrease V (s 0) (s 1)) := by
    unfold fixedDecrease
    apply relativeTicket.eachEdge
    apply relativeTicket.eachEdge
    apply relativeTicket.imp
    · apply relativeTicket.atPair
    apply relativeTicket.mem
  have ok : ∀ i, V.mem (push Z (fun _ => r) i) X := by
    rintro (_|i)
    · exact zx
    exact rx
  exact (b.move (s:=push Z (fun _ => r)) e tx ty 2 zx (fun i _ => ok i)).mp h

end IU13B2.Dyadic.InternalTree.Loom
