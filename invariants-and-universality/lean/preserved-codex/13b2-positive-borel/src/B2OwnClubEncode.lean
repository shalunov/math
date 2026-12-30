import B2OwnClubBound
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


theorem encodeFirstSlot (m : V.Map e W κ) (u : V.InjOn e W) (D : V.obj) :
    ∃ E, ∀ x, V.mem x W → ∀ z, V.atPair E (V.app e x) z ↔ V.atPair D x z := by
  obtain ⟨E,t⟩ := V.relate κ (V.sUnion (V.sUnion D)) (push e (V.env D))
    (fun s => ∃ x, V.atPair (s 2) x (s 0) ∧ V.atPair (s 3) x (s 1)) (by sets16410)
  change V.Rel κ (V.sUnion (V.sUnion D)) E (fun a z => ∃ x, V.atPair e x a ∧ V.atPair D x z) at t
  refine ⟨E,?_⟩
  intro x w z
  constructor
  · intro l
    obtain ⟨a,r,k,p,h⟩ := t.1 _ l
    have i := ordered_inj (M := V) h
    obtain ⟨y,b,c⟩ := (t.2 _ _ (m.2 _ w).1 (i.2.symm ▸ p)).mp l
    exact u _ _ (pair_domain m b).1 w (map_at m b) ▸ c
  intro l
  have d : V.mem z (V.sUnion (V.sUnion D)) :=
    (V.laws.union_spec _ _).mpr ⟨V.pair x z,(V.laws.union_spec _ _).mpr
      ⟨V.ordered x z,l,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
      (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
  exact (t.2 _ _ (m.2 _ w).1 d).mpr ⟨x,(m.2 _ w).2,l⟩

end IU13B2.Dyadic.InternalTree.Loom
