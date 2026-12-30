import B2OwnMenuBasic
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



def nextEntry (V : ZFCModel.{0}) (o δ ρ H C c q Z₀ z₀ z₁ z₂ K L a m : V.obj) :=
  ∃ r u μ Y ν N p k n v b g t f w α l e A z,
    a = V.ordered r u ∧ r = V.ordered μ Y ∧ V.mem μ ν ∧ V.mem ρ ν ∧ V.mem ν δ ∧
    m = V.ordered ν b ∧ b = V.ordered g N ∧ g = V.ordered p t ∧ t = V.ordered k v ∧
    V.mem p o ∧ V.mem n o ∧ k = V.succ n ∧ V.sub u k ∧ V.sub v k ∧
    V.atPair N q Z₀ ∧ V.atPair H ν A ∧
    (∀ i x, V.atPair N i x → V.mem i C ∧ V.Map x o A) ∧
    V.atPair N c z ∧ V.atPair z z₀ k ∧ V.atPair z z₁ u ∧ V.atPair z z₂ v ∧
    V.sub f w ∧ l = V.ordered f r ∧ e = V.ordered w m ∧ V.atPair L l α ∧ V.atPair K e α

theorem nextEntry.code (V : ZFCModel.{0}) (o δ ρ H C c q Z₀ z₀ z₁ z₂ K L a m : Nat) :
    V.D (fun s => nextEntry V (s o) (s δ) (s ρ) (s H) (s C) (s c) (s q) (s Z₀)
      (s z₀) (s z₁) (s z₂) (s K) (s L) (s a) (s m)) := by
  unfold nextEntry
  sets16410

end IU13B2.Dyadic.InternalTree.Loom
