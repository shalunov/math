import B2PatternEdges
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


def labelLink (V : ZFCModel.{0}) (X i k di dk y z : V.obj) :=
  (V.mem i X → V.mem k X ∧ V.mem di dk ∧ V.sub y z) ∧
    (¬V.mem i X → ¬V.mem k X → V.mem z y)

def labelAll (V : ZFCModel.{0}) (I J X W d w k : V.obj) :=
  ∀ i, V.mem i w → V.atPair I i k →
    ∀ j, StageArrow V J i k j →
    ∀ di dk z y p, V.atPair d i di → V.atPair d k dk →
      V.atPair W i z → V.atPair W k y → V.atPair j z p → labelLink V X i k di dk p y

structure adjacentLabels (V : ZFCModel.{0}) (L I J X W d : V.obj) : Prop where
  names : ∃ B, V.Map W V.omega B
  sizes : V.Map d V.omega V.omega
  old : ∀ i, V.mem i V.omega → V.mem (V.app W i) (V.app L i)
  step : ∀ k n j, V.mem k V.omega → V.mem n V.omega → chartPred V I k n →
    StageArrow V J k (V.succ n) j → labelLink V X k (V.succ n)
      (V.app d k) (V.app d (V.succ n)) (V.app j (V.app W k)) (V.app W (V.succ n))

theorem adjacentLabels.allAt (a : adjacentLabels V L I J X W d) (p₀ : fixedFrame V L I J U F)
    (kw : V.mem k V.omega) :
    labelAll V I J X W d V.omega k ↔ ∀ i j, V.mem i V.omega → V.atPair I i k →
    StageArrow V J i k j → labelLink V X i k (V.app d i) (V.app d k)
      (V.app j (V.app W i)) (V.app W k) := by
  have m := a.names.choose_spec
  constructor
  · intro h i j iw ik ar
    have e := p₀.diagram.admissible _ _ _ iw kw (.inr ik) ar
    exact h i iw ik j ar _ _ _ _ _ (a.sizes.2 _ iw).2 (a.sizes.2 _ kw).2 (m.2 _ iw).2
      (m.2 _ kw).2 (e.1.2 _ (a.old _ iw)).2
  intro h i iw ik j ar di dk z y q s₁ s₂ l r u
  have e := p₀.diagram.admissible _ _ _ iw kw (.inr ik) ar
  rw [← map_at m l] at u
  rw [← map_at a.sizes s₁,← map_at a.sizes s₂,← map_at e.1 u,← map_at m r]
  exact h _ _ iw ik ar

end IU13B2.Dyadic.InternalTree.Loom
