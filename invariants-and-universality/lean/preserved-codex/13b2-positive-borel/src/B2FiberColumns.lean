import B2FiberProjectionTruth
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

def fiberRow (V : ZFCModel.{0}) (X D g i h : V.obj) :=
  V.Map h D X ∧ ∀ x, V.mem x D → V.app h x = V.app (V.app g x) i

def fiberTuple (V : ZFCModel.{0}) (n X T U p a D g t : V.obj) :=
  V.Map g D U ∧ V.Map t n T ∧ ∀ i, V.mem i n →
    ∃ h, fiberRow V X D g i h ∧ fiberValue V p h a = V.app t i

theorem fiberRow.make (u : codes V n X U) (m : V.Map g₀ D U) (w : V.mem i n) :
    ∃ h, fiberRow V X D g₀ i h := by
  obtain ⟨R,r⟩ := V.relate D X (push g₀ (V.env i)) (fun s =>
    ∃ y, V.atPair (s 2) (s 0) y ∧ V.atPair y (s 3) (s 1)) (by int16410)
  change V.Rel D X R (fun x z => ∃ y, V.atPair g₀ x y ∧ V.atPair y i z) at r
  obtain ⟨g,t,d⟩ := select r (fun x a =>
    let b := m.2 _ a
    let c := ((u _).mp b.1).2 _ w
    ⟨_,c.1,_,b.2,c.2⟩)
  refine ⟨g,t,fun x a => ?_⟩
  obtain ⟨y,l,k⟩ := d _ a
  rw [map_at m l]
  exact (map_at ((u _).mp (pair_domain m l).2) k).symm

def fiberHolds (V : ZFCModel.{0}) (n X T U I K f p Y Y' : V.obj) :=
  ∀ a D g t, fiberIndex V I K f a D → fiberTuple V n X T U p a D g t →
    (fiberTruth V f a D g Y ↔ V.mem t Y')

theorem fiberHit.congr {R₁ R₂ : V.obj → Prop}
    (e : ∀ x, V.mem x D → (R₁ x ↔ R₂ x)) :
    fiberHit V f a D R₁ ↔ fiberHit V f a D R₂ :=
  ⟨fun ⟨_,u,h,w⟩ => ⟨_,u,h,fun x b => (w _ b).trans (e x b)⟩,
    fun ⟨_,u,h,w⟩ => ⟨_,u,h,fun x b => (w _ b).trans (e x b).symm⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
