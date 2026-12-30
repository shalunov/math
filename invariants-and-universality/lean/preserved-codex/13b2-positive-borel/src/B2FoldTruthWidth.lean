import B2FoldTruthDescent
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


theorem lowCopy.width (s₁ : lowCopy V A B f k w I K Z P E F L q) (u : V.mem k A) :
    V.mem w B := by
  have o := s₁.bridge.arrow.map_ordinal s₁.bridge.target u (ord_mem s₁.ordinal s₁.smaller)
  have t := (s₁.bridge.arrow.1.2 _ u).1
  rcases V.ord_compare s₁.ordinal o with r|r
  · have y : w = V.app f k := V.laws.ext _ _ fun _ => ⟨s₁.jump _,r _⟩
    rwa [y]
  exact s₁.bridge.target _ t _ r

theorem stagePreparation.aboveWidth
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (nw : V.mem n V.omega) (b : V.Ordinal β) (h : V.mem w β) :
    V.mem w (V.app α n) := by
  have d := s₃.collapsed.copy.placed.tree
  obtain ⟨g,u⟩ := d.diagram.arrow _ _ V.laws.infinity.1.1 nw (d.root _ nw)
  have j₁ := d.diagram.admissible _ _ _ V.laws.infinity.1.1 nw (d.root _ nw) u
  have l := (s₃.collapsed.original.2 _ nw).2 _ u
  have e := j₁.ordinal_sub_image (d.diagram.ranks _ V.laws.infinity.1.1)
    (d.diagram.ranks _ nw) s₃.collapsed.rootHeight.1 b
  exact (s₃.collapsed.original.1.2.1 _ nw).2.1 _ l _ (e _ h)

end IU13B2.Dyadic.InternalTree.Loom
