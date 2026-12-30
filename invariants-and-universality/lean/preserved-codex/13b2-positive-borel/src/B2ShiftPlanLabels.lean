import B2ShiftPlanJoin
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


variable {J₁ d₁ d₂ U₁ F₁ F₂ O₁ : V.obj}

variable (s₄ : runProgram V L I J U F P T E z G₁ K F₁ A f X D)

include s₄ in
theorem runProgram.labels (t : markedWords V L I J X R d) :
    ∃ W, adjacentLabels V L I J X W d ∧
      (∀ n, V.mem n V.omega → V.mem n X → V.app W n = V.app R n) ∧
      (∀ n, V.mem n V.omega → ¬V.mem n X → V.Ordinal (V.app W n)) ∧
      V.app W V.empty = V.app F₁ z := by
  obtain ⟨W,l,q,u⟩ := s₄.join t
  have h := s₄.frame
  have z₀ := V.laws.infinity.1.1
  have ar n w := h.diagram.arrow _ n z₀ w (h.root _ w)
  have rankAt n (w : V.mem n V.omega) (off : ¬V.mem n X) :
      V.mem (V.app W n) (V.app L n) ∧ V.Ordinal (V.app W n) := by
    obtain ⟨b,a⟩ := ar _ w
    have c := s₄.shifted w a
    have y := (c.plan.ranks.2 _ (s₄.inside w off a)).1
    rw [u _ _ w off a]
    exact ⟨h.diagram.ranks _ w _ c.bound _ y,ord_mem c.plan.bound y⟩
  refine ⟨W,⟨⟨_,l⟩,t.lengths,?_,?_⟩,q,fun _ w off => (rankAt _ w off).2,?_⟩
  · intro n w
    by_cases b : V.mem n X
    · rw [q _ w b]
      exact (t.word _ w b).1
    exact (rankAt _ w b).1
  · intro k m j w a p i
    have y := V.laws.infinity.1.2 _ a
    constructor
    · intro g
      have b : V.mem (V.succ m) X := Classical.byContradiction fun c => s₄.prior _ _ w a p c g
      rw [q _ w g,q _ y b]
      exact ⟨b,t.grows _ _ _ w a p i g⟩
    intro g b
    obtain ⟨j',t₁⟩ := ar _ w
    obtain ⟨b',t₂⟩ := ar _ y
    rw [u _ _ w g t₁,u _ _ y b t₂]
    exact (s₄.advance w a p t₁ i t₂ b (s₄.inside w g t₁)).2
  obtain ⟨b,a⟩ := ar _ z₀
  rw [u _ _ z₀ s₄.inactive a,s₄.start,fixedReflexive h.diagram z₀ a _ s₄.base.ranks]

end IU13B2.Dyadic.InternalTree.Loom
