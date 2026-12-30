import B2OrdinaryPlace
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


theorem axisPacket.localPayoff
    (p : axisPacket (levyPresentation V δ) R π κ γ ξ T U P Q)
    (a : axisHeights V δ ξ χ H K Y η)
    {B : V.obj} (v : fixedFrame V L I J U' F) (y₀ : V.app L V.empty = V.app H χ)
    (r : risingStock V W) (c : Count V G₁) (e : issuedEdges V L I J W G₁)
    (xr : V.mem x (C V)) (yr : V.mem y (C V)) (b : B = P ∨ B = Q)
    (u : adjacentLabels V L I J X W₁ d)
    (o : ∀ n, V.mem n V.omega → ¬ V.mem n X → V.Ordinal (V.app W₁ n))
    (s₁ : ¬ V.mem V.empty X → V.mem (V.app W₁ V.empty) η)
    (s₂ : ∀ n g, V.mem n V.omega → StageArrow V J V.empty n g → V.mem n X →
      V.mem (V.app W₁ n) (V.app g (V.app (sectionLevels V B x y) (V.app d n)))) :
    copiedSection V (scaleRequests V) ξ (sectionLevels V B x y) ∧
      ((B = P ∧ V.atPair R x y) ∨ (B = Q ∧ ¬ V.atPair R x y)) := by
  have tr : levelTree V ξ (sectionLevels V B x y) := by
    rcases b with rfl|rfl
    · exact (p.ground.sections x y).1
    exact (p.ground.sections x y).2
  have g := (a.scene v y₀ r c e).project a.room a.target tr u o s₁ s₂ (sectionLevels.read V B x y).1
  have z := sectionLevels.passes.mp (g.pass (scaleRequests.answer V))
  refine ⟨g,?_⟩
  rcases b with rfl|rfl
  · exact .inl ⟨rfl,(p.outer.positive _ _ xr yr).mp z⟩
  exact .inr ⟨rfl,(p.outer.negative _ _ xr yr).mp z⟩

end IU13B2.Dyadic.InternalTree.Loom
