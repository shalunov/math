import B2ContinuousValues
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
variable (dr : fixedDrop V L I J U α) (bx : V.mem β (V.app L V.empty))
variable (scale : scaleSegment V (V.app L V.empty) β γ χ r)
variable (dom : ∀ n j, V.mem n V.omega → StageArrow V J V.empty n j → V.mem (V.app α n) (V.app j γ))
include p₀ dr bx scale dom in
theorem fixedFrame.regularDescent : ∃ ξ, stageDrop V L I J U ξ β := by
  obtain ⟨ξ,m,t⟩ := p₀.scaleMap dr bx scale dom
  have d := p₀.diagram
  have z := V.laws.infinity.1.1
  refine ⟨ξ,⟨m,?_,?_⟩,?_⟩
  · intro i iw
    obtain ⟨b,w⟩ := d.arrow _ _ z iw (p₀.root _ iw)
    have y := p₀.scaleAt bx scale iw w
    have q := (pair_domain y.maps (t _ _ iw w)).2
    exact ⟨d.ranks _ iw _ y.top _ q,ord_mem y.ord q⟩
  · intro i k j iw kw lt ar
    obtain ⟨b,w⟩ := d.arrow _ _ z iw (p₀.root _ iw)
    obtain ⟨g,a⟩ := d.arrow _ _ z kw (p₀.root _ kw)
    have e := d.admissible _ _ _ iw kw (.inr lt) ar
    have v := e.atPair (d.ranks _ iw) (d.ranks _ kw)
      (p₀.scaleAt bx scale iw w).graph (t _ _ iw w)
    rw [← d.cocycle _ _ _ _ _ _ z iw kw (p₀.root _ iw) (.inr lt) w ar a _ scale.graph] at v
    exact (p₀.scaleAt bx scale kw a).grows _ _ (t _ _ kw a) _ _ v (dr.2.2 _ _ _ iw kw lt ar)
  intro i iw
  obtain ⟨b,w⟩ := d.arrow _ _ z iw (p₀.root _ iw)
  exact ⟨((p₀.scaleAt bx scale iw w).marks _ _ (t _ _ iw w)).2,
    fun j ar => ((p₀.scaleAt bx scale iw ar).marks _ _ (t _ _ iw ar)).1⟩

end IU13B2.Dyadic.InternalTree.Loom
