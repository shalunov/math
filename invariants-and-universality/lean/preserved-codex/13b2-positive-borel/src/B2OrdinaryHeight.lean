import B2OrdinaryLadder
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


theorem scaleLadder.next (h : scaleLadder V p ρ κ f) (m : V.mem i ρ) :
    V.mem (V.succ i) ρ := by
  obtain ⟨H,l⟩ := levels.exists_of_ordinal h.length.1.1
  exact (rowLimit.card h.length.1 l h.infinite).next _ m

theorem scaleLadder.high (h : scaleLadder V p ρ κ f) :
    V.mem p κ := by
  have z := h.length.1.1.1 _ h.infinite _ V.laws.infinity.1.1
  have t := scaleStep.properties (ord_mem h.height (h.graph.2 _ z).1) (h.step _ z)
  exact h.height.1 _ (h.graph.2 _ (h.next z)).1 _ t.2.1

theorem scaleLadder.card (h : scaleLadder V p ρ κ f) : V.Card κ := by
  refine ⟨h.height,?_⟩
  rintro β b ⟨g,m,_,t⟩
  obtain ⟨i,u,w⟩ := h.cofinal _ b
  have y := scaleStep.properties (ord_mem h.height (h.graph.2 _ u).1) (h.step _ u)
  have r := y.1.1
  exact smaller r (r.1.1 _ y.2.2.1 _ w)
    (ZFCModel.trans (sub_bound (h.height.1 _ (h.graph.2 _ (h.next u)).1)) (fixedBoundOnto m t))

theorem scaleLadder.closed (h : scaleLadder V p ρ κ f) : scaleClosure V κ := by
  intro β γ b c
  obtain ⟨i,q,d,e⟩ : ∃ i, V.mem i ρ ∧ V.mem β (V.app f i) ∧ V.mem γ (V.app f i) := by
    rcases h.height.2.2 _ _ b c with rfl|x|x
    · obtain ⟨i,u,s⟩ := h.cofinal _ b
      exact ⟨i,u,s,s⟩
    · obtain ⟨i,u,s⟩ := h.cofinal _ c
      exact ⟨i,u,h.height.2.1 _ (h.graph.2 _ u).1 _ s _ x,s⟩
    obtain ⟨i,u,s⟩ := h.cofinal _ b
    exact ⟨i,u,s,h.height.2.1 _ (h.graph.2 _ u).1 _ s _ x⟩
  have y := scaleStep.properties (ord_mem h.height (h.graph.2 _ q).1) (h.step _ q)
  obtain ⟨a,g,m,l,s⟩ := y.2.2.2
  have t := y.1.1.1.2.1 _ l
  exact ⟨_,_,_,t _ m _ d,t _ m _ e,(h.graph.2 _ (h.next q)).1,s⟩

end IU13B2.Dyadic.InternalTree.Loom
