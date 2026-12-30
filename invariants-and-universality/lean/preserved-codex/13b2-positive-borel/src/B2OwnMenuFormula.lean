import B2OwnMenuTotal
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



theorem moveTag.components :
    moveTag V m μ p k v N ↔ ∃ a b z, m = V.ordered μ a ∧ a = V.ordered b N ∧
      b = V.ordered p z ∧ z = V.ordered k v := by
  constructor
  · exact fun h => ⟨_,_,_,h,rfl,rfl,rfl⟩
  rintro ⟨_,_,_,e,rfl,rfl,rfl⟩
  exact e

theorem pairColumn {S₂ : V.obj} :
    V.atPair S₂ (V.ordered r u) m ↔ ∃ a, a = V.ordered r u ∧ V.atPair S₂ a m := by
  exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩

theorem legalLetter.code (V : ZFCModel.{0}) (δ o S₁ S₂ x y M₁ J k m : Nat) :
    V.D (fun s => legalLetter V (s δ) (s o) (s S₁) (s S₂) (s x) (s y) (s M₁) (s J) (s k) (s m)) := by
  unfold legalLetter
  simp only [moveTag.components,pairColumn,takeBits]
  sets16410

end IU13B2.Dyadic.InternalTree.Loom
