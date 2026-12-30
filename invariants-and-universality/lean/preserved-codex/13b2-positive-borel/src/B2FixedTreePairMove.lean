import B2FixedTreePairSelect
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

theorem fixedBundle.ticket (V : ZFCModel.{0}) (K f g r s t y : Nat) :
    relativeTicket V (fun _ u => fixedBundle V (u K) (u f) (u g) (u r) (u s) (u t) (u y)) := by
  unfold fixedBundle
  repeat' first | apply fixedProjection.ticket | apply relativeTicket.both |
    apply relativeTicket.hit | apply relativeTicket.output | apply relativeTicket.double

theorem fixedPack.ticket (V : ZFCModel.{0}) (K f g r s p : Nat) :
    relativeTicket V (fun X u => fixedPack V X (u K) (u f) (u g) (u r) (u s) (u p)) := by
  unfold fixedPack
  repeat' first | apply fixedBundle.ticket | apply relativeTicket.eachEdge |
    apply relativeTicket.each | apply relativeTicket.imp

theorem fixedPairs.move (h : fixedPairs V X) (e : Elementary V X Y j) (a : V.isTrans X)
    (b : V.isTrans Y) (w : V.mem V.omega X) : fixedPairs V Y := by
  have r : relativeTicket V (fun X _ => fixedPairs V X) := by
    unfold fixedPairs
    repeat' first | apply fixedPack.ticket | apply relativeTicket.map | apply relativeTicket.both |
      apply relativeTicket.each | apply relativeTicket.some
  exact (r.move (s:=fun _ => V.omega) e a b 0 w (fun _ _ => w)).mp h

theorem fixedPack.move {g r s : V.obj} (h : fixedPack V X K f g r s p)
    (e : Elementary V X Y j) (a : V.isTrans X) (b : V.isTrans Y)
    (k : V.mem K X) (fx : V.mem f X) (gx : V.mem g X)
    (rx : V.mem r X) (sx : V.mem s X) (px : V.mem p X) :
    fixedPack V Y (V.app j K) (V.app j f) (V.app j g) (V.app j r) (V.app j s) (V.app j p) := by
  let z := push K (push f (push g (push r (push s (fun _ => p)))))
  have ok : ∀ i, V.mem (z i) X := by
    rintro (_|_|_|_|_|i)
    · exact k
    · exact fx
    · exact gx
    · exact rx
    · exact sx
    exact px
  exact ((fixedPack.ticket V 0 1 2 3 4 5).move (s:=z) e a b 6 k (fun i _ => ok i)).mp h

end IU13B2.Dyadic.InternalTree.Loom
