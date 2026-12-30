import B2OwnFormulaHeld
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



def deskRow (V : ZFCModel.{0}) (B k g w l h : V.obj) :=
  ∃ a b c, a = V.ordered w l ∧ b = V.ordered g a ∧ c = V.ordered k b ∧ h = V.ordered B c

theorem deskRow.form (V : ZFCModel.{0}) (b k g w l h : Nat) :
    V.D (fun s => deskRow V (s b) (s k) (s g) (s w) (s l) (s h)) := by
  unfold deskRow
  sets16410

def deskTag (V : ZFCModel.{0}) (m l : V.obj) :=
  ∃ μ p v N a b c, a = V.ordered l v ∧ b = V.ordered p a ∧ c = V.ordered b N ∧ m = V.ordered μ c

theorem deskTag.form (V : ZFCModel.{0}) (m l : Nat) :
    V.D (fun s => deskTag V (s m) (s l)) := by
  unfold deskTag
  sets16410

theorem deskRow.read : deskRow V B k u w ℓ H ↔ H = historyRow V B k u w ℓ := by
  constructor
  · rintro ⟨_,_,_,rfl,rfl,rfl,rfl⟩
    rfl
  rintro rfl
  exact ⟨_,_,_,rfl,rfl,rfl,rfl⟩

theorem deskTag.read : deskTag V m ℓ ↔ rowTag V m ℓ := by
  constructor
  · rintro ⟨μ,p,v,N,_,_,_,rfl,rfl,rfl,rfl⟩
    exact ⟨_,_,_,_,rfl⟩
  rintro ⟨μ,p,v,N,rfl⟩
  exact ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
