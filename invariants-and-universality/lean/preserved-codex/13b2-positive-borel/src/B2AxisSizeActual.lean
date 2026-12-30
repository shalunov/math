import B2AxisSizeProject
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


theorem axisPacket.regularSections
    (p : axisPacket (levyPresentation V δ) R π κ γ ξ T U P Q)
    (a : actualAlphabet V δ) (w : Woodin V δ) :
    ∃ χ H η, regularRoom V χ H η ∧ V.mem ξ η ∧
      ∀ {L I J U' F X W₁ d x y B : V.obj},
        fixedFrame V L I J U' F → V.app L V.empty = V.app H χ →
        V.mem x (C V) → V.mem y (C V) → (B = P ∨ B = Q) →
        adjacentLabels V L I J X W₁ d →
        (∀ n, V.mem n V.omega → ¬ V.mem n X → V.Ordinal (V.app W₁ n)) →
        (¬ V.mem V.empty X → V.mem (V.app W₁ V.empty) η) →
        (∀ n g, V.mem n V.omega → StageArrow V J V.empty n g → V.mem n X →
          V.mem (V.app W₁ n) (V.app g (V.app (sectionLevels V B x y) (V.app d n)))) →
        ((B = P ∧ V.atPair R x y) ∨ (B = Q ∧ ¬ V.atPair R x y)) ∨
        ∃ α, fixedDrop V L I J U' α := by
  have t := p.heightAbove a w.1.1.1
  obtain ⟨χ,H,η,h,i⟩ := regularRoom.above p.outer.height (p.outer.height.1 _ t _ w.1.2.1)
  refine ⟨_,_,_,h,i,?_⟩
  intro L I J U' F X W₁ d x y B v y₀ xr yr b u o s₁ s₂
  have tr : levelTree V ξ (sectionLevels V B x y) := by
    rcases b with rfl|rfl
    · exact (p.ground.sections x y).1
    exact (p.ground.sections x y).2
  rcases h.project v y₀ i tr u o s₁ s₂ (sectionLevels.read V B x y).1 with g|g
  · left
    have z := sectionLevels.passes.mp g
    rcases b with rfl|rfl
    · exact .inl ⟨rfl,(p.outer.positive _ _ xr yr).mp z⟩
    exact .inr ⟨rfl,(p.outer.negative _ _ xr yr).mp z⟩
  exact .inr g

end IU13B2.Dyadic.InternalTree.Loom
