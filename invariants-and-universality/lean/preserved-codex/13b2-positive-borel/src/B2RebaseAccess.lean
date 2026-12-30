import B2RebaseChoice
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



variable {c₁' : returnData V} {g₀ : V.obj}

theorem stagePreparation.rebaseAt
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V σ) (v : levels V σ H) (x : V.app L V.empty = V.app H σ)
    (b : Inaccessible V β) (y : levels V δ W) (o : V.Ordinal δ) (bd : V.mem β δ)
    (t : Inaccessible V η) (a : V.mem η ℓ) (l : V.mem ℓ β) (k₁ : V.mem k η)
    (nw : V.mem n V.omega)
    (d : c₁'.base (V.app W η) k w) (e₁ : V.mem w β)
    (m : ∀ z ∈ c₁'.values w, V.mem z (V.app L n))
    (g : ∀ z ∈ c₁'.values w, V.mem z A)
    (p : pinnedCompression V L f Q D i n W ℓ β j Y u e)
    (r : ∀ z, V.mem z A → V.mem z (V.app D n) → carried V Y e f u z) :
    c₁'.newArrow f u (V.app L V.empty) (V.app D V.empty) Y (V.app W η) k w := by
  have la := b.1.1.1 _ l _ a
  have ld := o.1 _ bd _ l
  have ad := o.1 _ bd _ la
  obtain ⟨H₀,q⟩ := y.restrict o ad
  have p₀ := y.agree q o (below_top ad) (at_top _ _)
  have ay : V.mem (V.app W η) (protectedRank V W ℓ) :=
    (V.adjoin_iff _ _ _).mpr (.inl ((y.2 _ (below_top ld) _).mpr ⟨_,a,fun _ z => z⟩))
  have re := p.initial.base (protectedRank.trans y o ld) ay
  have tr := s₃.collapsed.copy.placed.tree.diagram.ranks _ nw
  have ac := s₃.collapsed.original.1.2.1 _ nw
  have root := s₃.full.2 _ V.laws.infinity.1.1
  apply lowCopy.pivot d t q p₀ h v x re (p.initial.insert (s₃.adjoin h v x b.2.1 nw))
    (p.initial.decoder (s₃.decoder h v x b.2.1 nw)) root.2.2 root.1 p.initial.descends
    (y.ordinals o (below_top ad) _ k₁)
  obtain ⟨H₁,q₁⟩ := y.restrict o bd
  have am := (y.2 _ (below_top bd) _).mpr ⟨_,la,show V.sub (V.app W η) (V.app W η) from fun _ z => z⟩
  rw [y.agree q₁ o (below_top bd) (at_top _ _)] at am
  intro z zm
  apply r _ (g _ zm)
  have lt := (s₃.full.2 _ nw).2.1
  have j₀ := (s₃.collapsed.copy.placed.tree).root _ nw
  obtain ⟨g₀,u₀⟩ := s₃.collapsed.copy.placed.tree.diagram.arrow _ _ V.laws.infinity.1.1 nw j₀
  have j₁ := s₃.collapsed.copy.placed.tree.diagram.admissible _ _ _ V.laws.infinity.1.1 nw j₀ u₀
  have big := (s₃.collapsed.original.2 _ nw).2 _ u₀
  have le := j₁.ordinal_sub_image (s₃.collapsed.copy.placed.tree.diagram.ranks _ V.laws.infinity.1.1)
    tr s₃.collapsed.rootHeight.1 b.1.1
  have ub := (V.ord_compare b.1.1 ac.2).resolve_left (fun eq =>
    not_self (le _ (eq _ big)))
  apply lt.insideRank ac.2 ub tr y o bd _ (m _ zm)
  rw [y.agree q₁ o (below_top bd) (at_top _ _)]
  exact lowCopy.rank d b q₁ e₁ am _ zm

end IU13B2.Dyadic.InternalTree.Loom
