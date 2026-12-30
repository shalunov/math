import B2FactorLiftTranspose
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


variable {g₀ g₁ g₂ C C' P' p' h₀ h₁ N₁ N₂ E₀ F₀ S₀ : V.obj}
variable (y₀ : pairedLift V η H σ H' A B X T f I K Z P E F W p ℓ e N₁ N₂ T' W' p' ℓ')

include y₀ in
theorem pairedLift.elementary (h : liftedValues V X T T' I K f p e p' j) :
    Elementary V T T' j := by
  refine ⟨h.1,h.2.1,?_⟩
  intro n nw L M m l d d' test s t a b eq
  obtain ⟨U,u⟩ := V.map_space n X
  obtain ⟨C,c,w⟩ := least_closed_factors m u l test
  obtain ⟨R,r⟩ := y₀.near.relation u L
  obtain ⟨R',r'⟩ := y₀.far.relation u M
  have z := ((fiberHolds.graph r).mp (wideReverse c _ (y₀.near.closed u m r))).2.2
  have q := ((fiberHolds.graph r').mp (w _ (y₀.far.closed u l r'))).2.2
  obtain ⟨v,D,g₀,i,t'⟩ := y₀.near.tuple u ((m _).mp a) nw
  have t₁ : fiberTuple V n X T' U p' (V.app e v) D g₀ t := by
    refine ⟨t'.1,(l _).mp b,?_⟩
    intro k k₁
    obtain ⟨g₁,r₀,t₂⟩ := t'.2.2 _ k₁
    refine ⟨_,r₀,?_⟩
    rw [eq _ k₁,← t₂,h.2.2 _ _ _ i r₀.1]
  exact (z _ _ _ _ i t').symm.trans ((y₀.hit i _).trans (q _ _ _ _ (y₀.index i) t₁))

include y₀ in
theorem pairedLift.constants (h : liftedValues V X T T' I K f p e p' j)
    (u : fiberConstants V X T K p i) (v : fiberConstants V X T' K p' i')
    (m : V.mem x X) : V.app j (V.app i x) = V.app i' x := by
  obtain ⟨g,z,r,d⟩ := u.2 _ m
  rw [← d,h.2.2 _ _ _ y₀.near.emptyIndex z]
  exact y₀.far.constantCompare v (y₀.index y₀.near.emptyIndex) z m r

end IU13B2.Dyadic.InternalTree.Loom
