import B2LowerRangeSpan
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


theorem stagePreparation.member (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (nw : V.mem n V.omega) : V.mem (V.app D n) A ∧ V.app f (V.app D n) = V.app Q n := by
  have c := s₃.collapsed.copy
  have q := (s₃.small.2 _ nw).1
  rw [c.placed.read nw] at q
  have g := (c.nodes _ nw).lands c.placed.hull q
  rwa [s₃.align _ nw] at g

theorem stagePreparation.pulled (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (nw : V.mem n V.omega)
    (r : stageMediator V (V.app Q n) Y (V.app D n) v (V.app R n) e)
    (m : V.mem x A) (b : V.mem x (V.app D n)) :
    V.mem (V.app v (V.app f x)) Y ∧ V.app e (V.app v (V.app f x)) = x := by
  have t := s₃.collapsed.copy
  obtain ⟨u,a⟩ := r.carry ((s₃.touch nw m).mpr b)
  exact ⟨u,a.trans ((t.nodes _ nw).read t.placed.hull m
    (t.placed.tree.diagram.ranks _ nw _ (s₃.full.2 _ nw).1 _ b) (t.placed.nodes nw))⟩

theorem chartHull.components (h : chartHull V P A T f) (b : V.mem (V.ordered x y) A) :
    V.mem x A ∧ V.mem y A := by
  have z := h.c.hull.elements _ b (Cross.pair_count V (V.pair x x) (V.pair x y))
  have w := z _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have g := h.c.hull.elements _ w (Cross.pair_count V x y)
  exact ⟨g _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),g _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

end IU13B2.Dyadic.InternalTree.Loom
