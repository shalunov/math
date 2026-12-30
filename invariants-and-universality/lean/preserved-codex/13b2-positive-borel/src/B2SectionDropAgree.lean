import B2SectionDropFold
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


def sameReading (V : ZFCModel.{0}) (Q R v Q' R' u Z ℓ : V.obj) :=
  ∀ x, V.mem x Q → (V.mem (V.app v x) Z ∨ V.app v x = Z ∨ V.app v x = ℓ) →
    V.mem x Q' ∧ V.app u x = V.app v x ∧ V.app R' x = V.app R x

theorem stagePreparation.agreement
    (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (mw : V.mem m V.omega) (nw : V.mem n V.omega)
    (u₂ : stageMediator V (V.app Q m) Y (V.app D m) v₀ (V.app R m) e)
    (u₃ : stageMediator V (V.app Q n) Y' (V.app D n) U' (V.app R n) E')
    (qy : V.mem Z₀ Y') (wy : V.mem ℓ Y')
    (point : ∀ x, V.mem x Z₀ → V.app e x = V.app E' x)
    (set : V.app e Z₀ = V.app E' Z₀) (wd : V.app e ℓ = V.app E' ℓ) :
    sameReading V (V.app Q m) (V.app R m) v₀ (V.app Q n) (V.app R n) U' Z₀ ℓ := by
  intro x xm r₀
  have cp := s₃.collapsed.copy
  have q := (s₃.small.2 _ mw).1
  rw [cp.placed.read mw] at q
  have a := (cp.nodes _ mw).lands cp.placed.hull
    (cp.placed.hull.trans (cp.placed.nodes mw) (cp.placed.tree.diagram.ranks _ mw) _ q _ xm)
  have key : V.mem (V.app v₀ x) Y' ∧ V.app e (V.app v₀ x) = V.app E' (V.app v₀ x) := by
    rcases r₀ with h|h|h
    · exact ⟨u₃.graph.target _ qy _ h,point _ h⟩
    · rw [h]
      exact ⟨qy,set⟩
    rw [h]
    exact ⟨wy,wd⟩
  have y := (u₂.square _ xm).symm.trans key.2
  have z : V.mem (V.app (V.app R m) x) (V.app D n) := by
    rw [y]
    exact (u₃.lift.1.2 _ key.1).1
  have p₀ := (s₃.touch nw a.1).mpr z
  obtain ⟨u,a₀⟩ := s₃.pulled nw u₃ a.1 z
  rw [a.2] at p₀ u a₀
  exact ⟨p₀,u₃.lift.2.1 _ _ u key.1 (a₀.trans y),(u₃.square _ p₀).symm.trans a₀⟩

end IU13B2.Dyadic.InternalTree.Loom
