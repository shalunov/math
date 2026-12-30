import B2RegularFoldMargin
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


theorem stagePreparation.margin (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (o : V.Ordinal β) (bw : V.mem V.omega β)
    (kw : V.mem k V.omega) (nw : V.mem n V.omega)
    (lt : V.atPair I k n) (a : StageArrow V J k n j) :
    rankMargin V (V.app L n) (V.app j (V.app D k)) (V.app D n) (V.app α n) := by
  have c := s₃.collapsed
  have r := c.copy.placed.tree
  have z := V.laws.infinity.1.1
  obtain ⟨j₀,v'⟩ := r.diagram.arrow _ _ z nw (r.root _ nw)
  have e₀ := r.diagram.admissible _ _ _ z nw (r.root _ nw) v'
  rw [x] at e₀
  have e := r.diagram.admissible _ _ _ kw nw (.inr lt) a
  have tx := r.diagram.ranks _ kw
  have ty := r.diagram.ranks _ nw
  have b := c.original.1.2.1 _ kw
  have dn := s₃.full.2 _ nw
  have dk := s₃.full.2 _ kw
  have an := c.original.1.2.1 _ nw
  exact rankMargin.make ty (r.towers h v x nw) (segmentTower.image h v e₀ ty)
    (segmentClosure.image h v e₀ ty) (e.1.2 _ b.1).1 (e.map_ordinal ty b.1 b.2)
    ((stageRegular.shift e tx ty b.1).mp (c.original.2 _ kw).1) (e.1.2 _ dk.1).1
    ((stageLevel.image e tx ty b.1 dk.1).mp dk.2.1) an.1 an.2 (c.original.2 _ nw).1
    dn.1 dn.2.1 (s₃.aboveWidth nw o bw) (c.original.1.2.2 _ _ _ kw nw lt a)

end IU13B2.Dyadic.InternalTree.Loom
