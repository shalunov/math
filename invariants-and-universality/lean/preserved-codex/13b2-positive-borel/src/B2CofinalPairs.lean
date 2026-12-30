import B2CofinalCompose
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.pairs (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (n : V.Map g₁ D X) :
    ∃ g, V.Map g D X ∧ (∀ y, V.mem y D → V.app g y = V.pair (V.app g₀ y) (V.app g₁ y)) ∧
      fiberValue V p g a = V.pair (fiberValue V p g₀ a) (fiberValue V p g₁ a) := by
  obtain ⟨R,k⟩ := V.relate D X (push g₀ (V.env g₁)) (fun s =>
    ∃ y z, V.atPair (s 2) (s 0) y ∧ V.atPair (s 3) (s 0) z ∧ s 1 = V.pair y z) (by int16410)
  change V.Rel D X R (fun x v => ∃ y z, V.atPair g₀ x y ∧ V.atPair g₁ x z ∧ v = V.pair y z) at k
  obtain ⟨g,l,b⟩ := select k (fun x w => by
    have y := (m.2 _ w).1
    have z := (n.2 _ w).1
    rw [c₀.second] at y z
    have e := rank_pair_mem c₀.high c₀.later y z
    rw [← c₀.second] at e
    exact ⟨_,e,_,_,(m.2 _ w).2,(n.2 _ w).2,rfl⟩)
  have eq : ∀ y, V.mem y D → V.app g y = V.pair (V.app g₀ y) (V.app g₁ y) := by
    intro y w
    obtain ⟨y',z',d,e,o⟩ := b _ w
    rwa [map_at m d,map_at n e]
  refine ⟨_,l,eq,V.laws.ext _ _ fun x => ?_⟩
  rw [V.laws.pair_spec]
  refine ⟨fun v => c₀.pairBack i m n l eq v,?_⟩
  rintro (rfl|rfl)
  · refine (c₀.memHit i m l).mpr ⟨D,fun _ h => h,i.hit,fun x v => iff_of_true v ?_⟩
    dsimp only
    rw [eq x v]
    exact (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  refine (c₀.memHit i n l).mpr ⟨D,fun _ h => h,i.hit,fun x v => iff_of_true v ?_⟩
  dsimp only
  rw [eq x v]
  exact (V.laws.pair_spec _ _ _).mpr (.inr rfl)


end IU13B2.Dyadic.InternalTree.Loom
