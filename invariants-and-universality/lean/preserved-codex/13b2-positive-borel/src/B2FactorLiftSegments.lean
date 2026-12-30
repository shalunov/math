import B2FactorLiftMatched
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


variable {c₁' : returnData V}
theorem stagePreparation.memberAt
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (b : Inaccessible V β) (y : levels V δ W) (o : V.Ordinal δ) (bd : V.mem β δ)
    (a : V.mem η ℓ) (l : V.mem ℓ β) 
    (nw : V.mem n V.omega)
    (d : c₁'.base (V.app W η) k w) (e₁ : V.mem w β)
    (zm : z ∈ c₁'.values w) (m : V.mem z (V.app L n)) : V.mem z (V.app D n) := by
  have la := b.1.1.1 _ l _ a
  have tr := s₃.collapsed.copy.placed.tree.diagram.ranks _ nw
  have ac := s₃.collapsed.original.1.2.1 _ nw
  obtain ⟨H₁,q₁⟩ := y.restrict o bd
  have am := (y.2 _ (below_top bd) _).mpr ⟨_,la,show V.sub (V.app W η) (V.app W η) from fun _ z => z⟩
  rw [y.agree q₁ o (below_top bd) (at_top _ _)] at am
  have lt := (s₃.full.2 _ nw).2.1
  have j₀ := (s₃.collapsed.copy.placed.tree).root _ nw
  obtain ⟨g₀,u₀⟩ := s₃.collapsed.copy.placed.tree.diagram.arrow _ _ V.laws.infinity.1.1 nw j₀
  have j₁ := s₃.collapsed.copy.placed.tree.diagram.admissible _ _ _ V.laws.infinity.1.1 nw j₀ u₀
  have big := (s₃.collapsed.original.2 _ nw).2 _ u₀
  have le := j₁.ordinal_sub_image (s₃.collapsed.copy.placed.tree.diagram.ranks _ V.laws.infinity.1.1)
    tr s₃.collapsed.rootHeight.1 b.1.1
  have ub := (V.ord_compare b.1.1 ac.2).resolve_left (fun eq =>
    not_self (le _ (eq _ big)))
  apply lt.insideRank ac.2 ub tr y o bd _ m
  rw [y.agree q₁ o (below_top bd) (at_top _ _)]
  exact lowCopy.rank d b q₁ e₁ am _ zm

theorem stagePreparation.inSegment
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (b : Inaccessible V β) (y : levels V δ W) (o : V.Ordinal δ) (bd : V.mem β δ)
    (a : V.mem η ℓ) (l : V.mem ℓ β) 
    (nw : V.mem n V.omega)
    (d : c₁'.base (V.app W η) k w) (e₁ : V.mem w β)
    (m : ∀ z ∈ c₁'.values w, V.mem z (V.app L n))
    : ∀ z ∈ c₁'.values w, V.mem z (V.app D n) := by
  intro z zm
  exact s₃.memberAt b y o bd a l nw d e₁ zm (m _ zm)

end IU13B2.Dyadic.InternalTree.Loom
