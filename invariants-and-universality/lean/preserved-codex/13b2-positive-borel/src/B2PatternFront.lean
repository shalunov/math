import B2PatternChain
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


theorem adjacentLabels.realize (a : adjacentLabels V L I J X W d)
    (p₀ : fixedFrame V L I J U F)
    (off : ∀ i, V.mem i V.omega → ¬ V.mem i X → V.Ordinal (V.app W i))
    (digit : ∀ i g, V.mem i V.omega → StageArrow V J V.empty i g → V.mem i X →
      V.mem (V.app T (V.app d i)) (V.app L V.empty) ∧
      V.mem (V.app W i) (V.app g (V.app T (V.app d i))))
    (z : V.mem Z (V.app L V.empty)) (r : V.mem R (V.app L V.empty))
    (u : ∀ i, V.mem i V.omega → V.sub (V.app T i) Z)
    (node : nodeEdges V Z R) :
    oldPlayLabels V L I J T R X W d := by
  have chain {i k j} (iw : V.mem i V.omega) (kw : V.mem k V.omega) (lt : V.atPair I i k)
      (ar : StageArrow V J i k j) := (a.allAt p₀ kw).mp (a.chain p₀ off _ kw) _ _ iw lt ar
  have diag := p₀.diagram
  have w := V.laws.infinity.1.1
  have read {i g} (iw : V.mem i V.omega) (ar : StageArrow V J V.empty i g) (im : V.mem i X) :
      V.mem (V.app W i) (V.app g Z) := by
    obtain ⟨q,y⟩ := digit _ _ iw ar im
    have e := diag.admissible _ _ _ w iw (p₀.root _ iw) ar
    exact (e.sub_iff (diag.ranks _ w) (diag.ranks _ iw) q z).mpr (u _ (a.sizes.2 _ iw).1) _ y
  refine ⟨a.names,a.sizes,a.old,fun _ _ _ iw kw t ar => (chain iw kw t ar).2,digit,?_,?_⟩
  · intro i k iw kw lt im
    obtain ⟨j,ar⟩ := diag.arrow _ _ iw kw (.inr lt)
    have b := (chain iw kw lt ar).1 im
    exact ⟨b.1,b.2.1⟩
  intro i k j g iw kw lt ar gr im
  have v := (chain iw kw lt ar).1 im
  have e := diag.admissible _ _ _ w kw (p₀.root _ kw) gr
  refine ⟨r,node.shiftPair (diag.ranks _ w) (diag.ranks _ kw) e z r ?_ (read kw gr v.1) v.2.2⟩
  obtain ⟨f,s'⟩ := diag.arrow _ _ w iw (p₀.root _ iw)
  rw [diag.cocycle _ _ _ _ _ _ w iw kw (p₀.root _ iw) (.inr lt) s' ar gr _ z]
  exact ((diag.admissible _ _ _ iw kw (.inr lt) ar).mem_iff (a.old _ iw)
    ((diag.admissible _ _ _ w iw (p₀.root _ iw) s').1.2 _ z).1).mpr (read iw s' im)

end IU13B2.Dyadic.InternalTree.Loom
