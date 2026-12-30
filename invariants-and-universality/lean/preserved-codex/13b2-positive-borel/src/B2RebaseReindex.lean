import B2RebasePointed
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



def lowered (V : ZFCModel.{0}) (π u x : V.obj) := V.app u (V.app π x)

def replaced (V : ZFCModel.{0}) (π u A B f k ℓ I K Z P E F L q : V.obj) :=
  lowCopy V A (lowered V π u B) (lowered V π u f) k (lowered V π u ℓ)
    (lowered V π u I) K Z (lowered V π u P) (lowered V π u E) (lowered V π u F)
    (lowered V π u L) (lowered V π u q)

theorem lowCopy.reindex (c : lowCopy V A B f k ℓ I K Z P E F L q)
    (p : rebase V X Y e A) (h : chartInsert V X) (w : V.mem V.omega X)
    (r : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (m : V.mem k A)
    (l : ∀ z ∈ lowData (V := V) B f ℓ I P E F L q, carried V X e π u z) :
    replaced V π u A B f k ℓ I K Z P E F L q := by
  have b₁ := l B (by simp [lowData])
  have f₁ := l f (by simp [lowData])
  have l₁ := l ℓ (by simp [lowData])
  have i₁ := l I (by simp [lowData])
  have p₁ := l P (by simp [lowData])
  have e₁ := l E (by simp [lowData])
  have t₁ := l F (by simp [lowData])
  have s₁ := l L (by simp [lowData])
  have q₁ := l q (by simp [lowData])
  unfold replaced lowered
  apply p.condition h w r v a b₁.1 f₁.1 i₁.1 p₁.1 e₁.1 t₁.1 s₁.1 q₁.1 m l₁.1
  rwa [b₁.2,f₁.2,l₁.2,i₁.2,p₁.2,e₁.2,t₁.2,s₁.2,q₁.2]

end IU13B2.Dyadic.InternalTree.Loom
