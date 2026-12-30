import B2OwnRoundCodes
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


variable {X₁ j₁ i₁ B' f₁ p₂ k₂ n₂ u₂ v₂ N₂ m₂ : V.obj}


structure roundData (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (D κ c Z₂ q Z₀ G₁ W₁ Z₁ d X₁ ξ γ H A' j₁ i₁ τ W A₀ B₀ β B' K L Q : V.obj) : Prop where
  codes : roundCodes G a.H κ c Z₂ q Z₀ G₁ W₁ Z₁
  charts : chartLists V D
  large : Woodin V δ
  book : firstBook G a X₁ ξ γ H A' j₁ i₁ τ W A₀ B₀ β B' K L Q
  length : lengthRead V δ (V.app a.H δ) d
  tree : ∀ x y, V.sub x V.omega → V.sub y V.omega → levelTree V ξ (sectionLevels V X₁ x y)
  x : V.mem X₁ D
  y : V.mem ξ D
  j : V.mem j₁ D
  tags : V.mem K D
  rows : V.mem L D
  reply : V.mem Q D

/-- The reply retained in the odd carrier. -/
def oddRecord (V : ZFCModel.{0}) (T i L j₁ f ν Y W₁ Z₁ w : V.obj) :=
  V.atPair (V.app i L) (V.ordered f (V.ordered ν Y)) (V.app i j₁) ∧
  V.atPair Y W₁ Z₁ ∧ letterSpace V T ν Y Y w

theorem lowerRequest.space (r : lowerRequest V X t μ N χ z) :
    ∃ C, V.mem C X ∧ stageLevel V X χ C ∧ V.mem N C := by
  obtain ⟨_,_,_,_,_,_,C,e,y,w,_⟩ := r.1
  exact ⟨C,e,y,w⟩

end IU13B2.Dyadic.InternalTree.Loom
