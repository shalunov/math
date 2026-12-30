import B2OwnRoundHeld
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

variable {X₂ W₂ T₂ E₂ f₂ j₂ k₃ f₃ μ₃ Y₃ w₃ : V.obj}
variable {Y₄ μ₄ k₄ B₄ f₄ ℓ₄ : V.obj}

def savesReplies (V : ZFCModel.{0}) (D T X δ H κ ρ L j₁ W₁ Z₁ θ E ν : V.obj) :=
  ∀ B k f μ Y ℓ, heldReply V D T δ H κ ρ L j₁ W₁ Z₁ θ B k f μ Y ℓ →
    V.app E (V.ordered μ Y) = V.ordered μ Y ∧
    heldReply V D X δ H κ ρ L j₁ W₁ Z₁ (V.app E ν) B k f μ Y ℓ

theorem roundData.save (a : roundData G a₀ D κ c Z₂ q Z₀ G₁ W₁ Z₁ d X₁ ξ γ H A' j₁ i₁ τ W A₀ B₀ β B' K L Q)
    (p : storedCut V D T i δ a₀.H κ ρ)
    (u : storedCut V D X i' δ a₀.H κ ρ)
    (v : storedCut V D B k δ a₀.H κ ρ)
    (lt : V.mem θ ν) (rn : V.mem ρ ν) (nm : V.mem ν μ) (mw : V.mem μ w)
    (wd : V.mem w δ) (large : Inaccessible V w)
    (line : oddRecord V B k L j₁ f μ Y W₁ Z₁ w)
    (e : Elementary V T X E) (join : sharedRank V B X w)
    (fix : ∀ x, V.mem x ν → V.app E x = x) (jump : V.sub w (V.app E ν))
    (cover : ∀ C β, sharedRank V C T β → V.mem β ν → sharedRank V C X β)
    (legal : V.atPair (V.app i' Q) (V.app E m) (V.ordered μ Y)) :
    heldReply V D X δ a₀.H κ ρ L j₁ W₁ Z₁ (V.app E ν) B k f μ Y w ∧
    savesReplies V D T X δ a₀.H κ ρ L j₁ W₁ Z₁ θ E ν := by
  have o := large.1.1
  have nw := o.1 _ mw _ nm
  have nd := a.large.1.1.1.1 _ wd _ nw
  have rm := (ord_mem o mw).1 _ nm _ rn
  have t := u.path.target
  have inX := (sharp_ambient_ordered_mem_fields t (t _ (u.path.arrow.1.2 _ a.reply).1 _ legal)).2
  refine ⟨⟨v,line,large,wd,rm,inX,join,jump⟩,?_⟩
  intro _ _ _ _ _ _ h
  exact h.next p.path u.path lt nd nw o e fix jump cover

end IU13B2.Dyadic.InternalTree.Loom
