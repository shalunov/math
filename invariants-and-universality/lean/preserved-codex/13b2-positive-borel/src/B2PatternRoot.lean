import B2PatternInside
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


theorem frameCopy.rootValue (p₀ : frameCopy V L I J U F P A T f π R)
    (kw : V.mem k V.omega) (ar : StageArrow V J V.empty k j)
    (a : V.mem x A) (m : V.mem x (V.app L V.empty)) :
    V.mem (V.app j x) A ∧ V.mem (V.app j x) (V.app L k) ∧
    atStage V (V.app f I) (V.app f J) (V.app f L) π k (V.app f (V.app j x)) x := by
  have u := p₀.placed
  have z := V.laws.infinity.1.1
  obtain ⟨am,bm,s₁,s₂⟩ := u.arrowValue z kw (u.tree.root _ kw) ar a m
  have y := u.memberValue z a m
  have t := (p₀.rootMap.1.2 _ y).2
  rw [p₀.root.read u.hull a m (u.nodes z)] at t
  refine ⟨am,bm,u.memberValue kw am bm,_,y,t,?_,fun _ => ⟨_,s₁,s₂⟩⟩
  rintro rfl
  rw [fixedReflexive u.tree.diagram z ar _ m]

structure oldPlayLabels (V : ZFCModel.{0}) (L I J T R X W d : V.obj) : Prop where
  names : ∃ B, V.Map W V.omega B
  sizes : V.Map d V.omega V.omega
  old : ∀ i, V.mem i V.omega → V.mem (V.app W i) (V.app L i)
  down : ∀ i k j, V.mem i V.omega → V.mem k V.omega →
    V.atPair I i k → StageArrow V J i k j → ¬V.mem i X → ¬V.mem k X →
    V.mem (V.app W k) (V.app j (V.app W i))
  digit : ∀ i g, V.mem i V.omega → StageArrow V J V.empty i g → V.mem i X →
    V.mem (V.app T (V.app d i)) (V.app L V.empty) ∧ V.mem (V.app W i) (V.app g (V.app T (V.app d i)))
  active : ∀ i k, V.mem i V.omega → V.mem k V.omega → V.atPair I i k → V.mem i X →
    V.mem k X ∧ V.mem (V.app d i) (V.app d k)
  continues : ∀ i k j g, V.mem i V.omega → V.mem k V.omega →
    V.atPair I i k → StageArrow V J i k j → StageArrow V J V.empty k g → V.mem i X →
    V.mem R (V.app L V.empty) ∧
      V.mem (V.pair (V.app j (V.app W i)) (V.app W k)) (V.app g R)

end IU13B2.Dyadic.InternalTree.Loom
