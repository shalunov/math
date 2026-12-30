import B2OwnShiftGate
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}


variable {g₁ : V.obj}

def boardNode (V : ZFCModel.{0}) (n x y f : V.obj) :=
  V.ordered n (V.ordered x (V.ordered y f))

def offsetBits (V : ZFCModel.{0}) (x k v : V.obj) :=
  ∀ i, V.mem i v ↔ V.mem i k ∧ ∃ j, j = V.succ i ∧ V.mem j x

def oneLater (V : ZFCModel.{0}) (o ξ X n a b f : V.obj) :=
  n = o ∨ ∃ k u v g, V.mem k n ∧ n = V.succ k ∧ takeBits V b k u ∧
    offsetBits V a k v ∧ V.Map g k ξ ∧ V.sub g f ∧ V.mem (boardNode V k u v g) X

def delayedTree (V : ZFCModel.{0}) (ξ X X₁ : V.obj) :=
  ∀ n a b f, V.mem (boardNode V n a b f) X₁ ↔ V.mem n V.omega ∧ V.sub a n ∧
    V.sub b n ∧ V.Map f n ξ ∧ oneLater V V.empty ξ X n a b f

theorem boardNode.inj (e : boardNode V n x y f = boardNode V k a b g₁) :
    n = k ∧ x = a ∧ y = b ∧ f = g₁ := by
  obtain ⟨p,q⟩ := ordered_inj (M:=V) e
  obtain ⟨r,t⟩ := ordered_inj q
  exact ⟨p,r,ordered_inj t⟩

theorem boardNode.parts :
    z = boardNode V n x y f ↔ ∃ u v, z = V.ordered n u ∧ u = V.ordered x v ∧ v = V.ordered y f :=
  ⟨fun h => ⟨_,_,h,rfl,rfl⟩,by rintro ⟨_,_,h,rfl,rfl⟩; exact h⟩

theorem boardNode.hit :
    V.mem (boardNode V n x y f) X ↔ ∃ z, V.mem z X ∧ z = boardNode V n x y f :=
  ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨_,h,rfl⟩; exact h⟩

end IU13B2.Dyadic.InternalTree.Loom
