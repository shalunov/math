import B2ContinuousBound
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
include p₀ bx scale in
theorem fixedFrame.scaleAt (nw : V.mem n V.omega) (ar : StageArrow V J V.empty n j) :
    scaleSegment V (V.app L n) (V.app j β) (V.app j γ) (V.app j χ) (V.app j r) := by
  have z := V.laws.infinity.1.1
  exact scale.shift (p₀.diagram.admissible _ _ _ z nw (p₀.root _ nw) ar) (p₀.diagram.ranks _ z)
    (p₀.diagram.ranks _ nw) bx

include p₀ dr bx scale dom in
theorem fixedFrame.scaleMap :
    ∃ ξ, V.Map ξ V.omega (V.sUnion U) ∧ ∀ n j, V.mem n V.omega → StageArrow V J V.empty n j →
      V.atPair (V.app j r) (V.app α n) (V.app ξ n) := by
  have z := V.laws.infinity.1.1
  obtain ⟨B,t⟩ := V.relate V.omega (V.sUnion U) (push J (push r (push α (V.env V.empty))))
    (fun s => fixedRead V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold fixedRead StageArrow; sets16410)
  change V.Rel V.omega (V.sUnion U) B (fixedRead V J r α V.empty) at t
  obtain ⟨ξ,q,d⟩ := select t (by
    intro n nw
    obtain ⟨b,v⟩ := p₀.diagram.arrow _ _ z nw (p₀.root _ nw)
    have e := p₀.diagram.admissible _ _ _ z nw (p₀.root _ nw) v
    have s' := p₀.scaleAt bx scale nw v
    have y := s'.maps.2 _ (dom _ _ nw v)
    exact ⟨_,(V.laws.union_spec _ _).mpr
      ⟨_,(p₀.levels.2 _ nw).1,p₀.diagram.ranks _ nw _ s'.top _ y.1⟩,_,_,_,v,
      (e.1.2 _ scale.graph).2,(dr.1.2 _ nw).2,y.2⟩)
  refine ⟨_,q,?_⟩
  intro n j nw ar
  obtain ⟨b,g,w,t₀,a,y,u⟩ := d n nw
  rw [p₀.diagram.unique _ _ _ _ t₀ ar] at a
  have e := p₀.diagram.admissible _ _ _ z nw (p₀.root _ nw) ar
  rwa [map_at e.1 a,map_at dr.1 y]

end IU13B2.Dyadic.InternalTree.Loom
