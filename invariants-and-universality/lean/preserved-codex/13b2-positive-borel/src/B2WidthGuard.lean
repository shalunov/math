import B2WidthIssuer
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


def widthUp (V : ZFCModel.{0}) (f a ℓ : V.obj) :=
  ∀ x, V.mem x ℓ → ∃ y, V.mem y a ∧ ∃ z, V.mem z ℓ ∧ V.atPair f y z ∧ (x = z ∨ V.mem x z)

def widthGuard (V : ZFCModel.{0}) (X w ℓ : V.obj) :=
  V.mem w ℓ ∧ ∀ a, V.mem a ℓ →
    (∀ f, V.mem f X → V.Map f a ℓ → ¬ widthUp V f a ℓ) ∧
    ∀ P, V.mem P X → (∀ x, V.mem x P → V.sub x a) →
      ∀ p, V.mem p X → V.Map p ℓ P → ¬ widthCode V P ℓ p

theorem widthGuard.ticket (V : ZFCModel.{0}) (w l : Nat) :
    relativeTicket V (fun X s => widthGuard V X (s w) (s l)) := by
  have z (f a b : Nat) : relativeTicket V (fun _ s => widthUp V (s f) (s a) (s b)) := by
    unfold widthUp
    repeat' first | apply relativeTicket.inside | apply relativeTicket.hit |
      apply relativeTicket.atPair | apply relativeTicket.both | apply relativeTicket.either |
      apply relativeTicket.eq | apply relativeTicket.mem
  unfold widthGuard
  repeat' first | apply relativeTicket.mem | apply relativeTicket.map |
    apply widthCode.ticket | apply z | apply relativeTicket.neg | apply relativeTicket.inside |
    apply relativeTicket.each | apply relativeTicket.both |
    apply relativeTicket.imp

theorem widthGuard.down (l : Inaccessible V ℓ) (X : V.obj) : widthGuard V X V.omega ℓ := by
  refine ⟨l.2.1,fun a m => ⟨?_,?_⟩⟩
  · intro f _ t c
    refine l.2.2.1.2.2 _ m ⟨f,t,?_⟩
    intro x h
    obtain ⟨y,b,z,_,d,r⟩ := c _ h
    exact ⟨_,b,by rw [map_at t d]; exact r⟩
  intro P _ q p _ g r
  have u : V.AtMost ℓ P := by
    refine ⟨_,g,?_⟩
    intro x y i j k
    have t := (g.2 _ j).2
    rw [← k] at t
    exact r.2 _ i _ j _ (g.2 _ i).1 (g.2 _ i).2 t
  obtain ⟨b,n,w⟩ := l.2.2.2 _ m
  have z : V.sub P (V.power a) := fun _ h => (V.laws.power_spec _ _).mpr (q _ h)
  exact smaller l.1 n (ZFCModel.trans u (ZFCModel.trans (sub_bound z) w))

end IU13B2.Dyadic.InternalTree.Loom
