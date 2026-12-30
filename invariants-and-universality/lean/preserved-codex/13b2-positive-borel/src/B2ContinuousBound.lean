import B2ContinuousScale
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


variable (p₀ : fixedFrame V L I J U F)
variable (h : Inaccessible V κ) (v₁ : IU13B1.Large.levels V κ H) (x₁ : V.app L V.empty = V.app H κ)
variable (dr : fixedDrop V L I J U α)
include p₀ h v₁ x₁ dr in
theorem fixedFrame.ordinalBound
    (span : ∀ k m j, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
      StageArrow V J k (V.succ m) j → ∃ K, NominalSpan V (V.app L k) (V.app L (V.succ m)) j K) :
    ∃ γ, V.mem γ κ ∧ ∀ n j, V.mem n V.omega → StageArrow V J V.empty n j →
      V.mem (V.app α n) (V.app j γ) := by
  obtain ⟨G₁,c,d⟩ := chartCount.rangeOfMap dr.1 (V.refl_bound _)
  obtain ⟨γ,m,t⟩ := p₀.collectRoot h v₁ (p₀.coverAll h v₁ x₁ span) c
  refine ⟨γ,m,?_⟩
  intro n j nw ar
  have w := V.laws.infinity.1.1
  have r := dr.2.1 _ nw
  obtain ⟨b,k,u,e,q⟩ := t _ _ nw (d _ nw) r.1
  rw [p₀.diagram.unique _ _ _ _ u ar] at q
  have l := p₀.diagram.admissible _ _ _ w nw (p₀.root _ nw) ar
  have z := p₀.diagram.ranks _ nw
  have sub : V.sub κ (V.app L V.empty) := by rw [x₁];exact v₁.ordinals h.1.1 (at_top _ _)
  have a := h.1.1.1 _ m _ e
  exact (l.map_ordinal z (sub _ m) (ord_mem h.1.1 m)).1 _
    ((l.mem_iff (sub _ a) (sub _ m)).mpr e) _ (ordinal_in_shifted_rank h v₁ x₁ z l a r.2 q)

end IU13B2.Dyadic.InternalTree.Loom
