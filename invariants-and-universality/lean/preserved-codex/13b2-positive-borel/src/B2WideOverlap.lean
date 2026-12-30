import B2WideKept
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



variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)

include s₃ in
theorem stagePreparation.touch (nw : V.mem n V.omega) (xa : V.mem x A) :
    V.mem (V.app f x) (V.app Q n) ↔ V.mem x (V.app D n) := by
  have c := s₃.collapsed.copy
  have u := (s₃.small.2 _ nw).1
  rw [c.placed.read nw] at u
  have d := (c.nodes _ nw).lands c.placed.hull u
  rw [s₃.align _ nw] at d
  rw [← d.2]
  exact c.placed.hull.c.reflects xa d.1

include s₃ in
theorem stagePreparation.inside (nw : V.mem n V.omega)
    (x₀ : V.mem x (V.app Q V.empty)) (y : V.mem (V.app i x) (V.app D n)) :
    V.mem x (V.app Q n) := by
  have c := s₃.collapsed.copy
  have w := V.laws.infinity.1.1
  have p := s₃.collapsed.diagram.diagram.ranks _ w _ (s₃.small.2 _ w).1 _ x₀
  rw [c.placed.read w] at p
  obtain ⟨a,b⟩ := c.root.lands c.placed.hull p
  rw [s₃.reads _ x₀] at y
  exact b ▸ (s₃.touch nw a).mpr y

include s₃ in
theorem stagePreparation.startAt (xa : V.mem x A) (x₀ : V.mem x (V.app D V.empty)) :
    V.mem (V.app f x) (V.app Q V.empty) ∧ V.app i (V.app f x) = x := by
  have c := s₃.collapsed.copy
  have w := V.laws.infinity.1.1
  have p := (s₃.touch w xa).mpr x₀
  exact ⟨p,(s₃.reads _ p).trans (c.root.read c.placed.hull xa
    (c.placed.tree.diagram.ranks _ w _ (s₃.full.2 _ w).1 _ x₀) (c.placed.nodes w))⟩

end IU13B2.Dyadic.InternalTree.Loom
