import B2GameTriple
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


variable {ω₁ J₁ U₁ E₁ y₁ b₁ o₁ : V.obj}
variable {C₁ O₁ R₁ F₁ E₂ A₁ M₁ V₁ Y₂ : V.obj}
variable {L₀ L₁ D₀ D₁ E₀ W₀ R₀ J₂ L₂ D₂ : V.obj}

def woven (V : ZFCModel.{0}) (Z F L R : V.obj) :=
  ∀ i, V.mem i V.omega →
    V.app F (V.app Z i) = V.app L i ∧ V.app F (V.succ (V.app Z i)) = V.app R i

theorem woven.next (h : woven V Z F L R) (c : doubleClock V Z)
    (iw : V.mem i V.omega) : V.app F (V.succ (V.succ (V.app Z i))) = V.app L (V.succ i) := by
  rw [← c.step _ iw]
  exact (h _ (V.laws.infinity.1.2 _ iw)).1

theorem woven.start (h : woven V Z F L R) (c : doubleClock V Z) :
    V.app F V.empty = V.app L V.empty := by
  have b := (h _ V.laws.infinity.1.1).1
  rwa [c.start] at b

theorem woven.rise (h : woven V Z F L R) (c : doubleClock V Z)
    (a : ∀ i, V.mem i V.omega → V.mem (V.app L i) (V.app R i) ∧
      V.mem (V.app R i) (V.app L (V.succ i))) :
    ∀ k, V.mem k V.omega → V.mem (V.app F k) (V.app F (V.succ k)) := by
  intro k w
  obtain ⟨i,g,rfl|rfl⟩ := c.cover _ w
  · rw [(h _ g).1,(h _ g).2]
    exact (a _ g).1
  rw [(h _ g).2,h.next c g]
  exact (a _ g).2

def earlierPlace (V : ZFCModel.{0}) (Z D : V.obj) :=
  ∀ i, V.mem i V.omega → V.app D i = V.empty ∨
    ∃ j, V.mem j i ∧ V.app D i = V.succ (V.app Z j)

theorem earlierPlace.before (p : earlierPlace V Z D₀) (c : doubleClock V Z)
    (h : woven V Z D D₀ Z) :
    ∀ k, V.mem k V.omega → V.mem (V.app D k) (V.succ k) := by
  intro k w
  obtain ⟨i,g,rfl|rfl⟩ := c.cover _ w
  · rw [(h _ g).1]
    rcases p _ g with e|⟨j,jw,e⟩
    · rw [e]
      exact zeroBeforeTick w
    rw [e]
    exact below_top (c.before _ g _ jw)
  rw [(h _ g).2]
  exact below_top (at_top _ _)

end IU13B2.Dyadic.InternalTree.Loom
