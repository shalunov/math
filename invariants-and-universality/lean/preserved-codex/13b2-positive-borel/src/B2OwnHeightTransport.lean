import B2OwnHeightReturn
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


theorem blockPlacement.reflect (s : blockPlacement V X J H) (o : V.Ordinal κ)
    (a : V.sub J κ) (d : V.mem i κ) (l : V.mem j κ)
    (b : V.mem i X) (c : V.mem j X) :
    V.mem (V.app H i) (V.app H j) ↔ V.mem i j := by
  refine ⟨?_,s.order _ _ b c⟩
  intro e
  rcases o.2.2 _ _ d l with h|h|h
  · rw [h] at e
    exact (not_self e).elim
  · exact h
  exact (not_self (o.2.1 _ (a _ (s.map.2 _ b).1) _ (s.order _ _ c b h) _ e)).elim

theorem frontPiece.transport (p : frontPiece V z i P)
    (s : blockPlacement V X J H) (o : V.Ordinal κ) (a : V.sub J κ) (d : V.mem i κ)
    (b : V.mem i X) (m : V.Map z n κ) (l : shortComposite V z H t₀)
    (u : frontPiece V t₀ (V.app H i) Q) : shortComposite V P H Q := by
  intro x
  rw [u,l]
  constructor
  · rintro ⟨⟨k,y,z',rfl,e,t⟩,k',z'',w,v⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj w
    rw [← map_at s.map t] at v
    exact ⟨k,y,z',rfl,p.edge.mpr ⟨e,(s.reflect o a (pair_domain m e).2 d
      (pair_domain s.map t).1 b).mp v⟩,t⟩
  rintro ⟨k,y,z',rfl,e,t⟩
  obtain ⟨h,r⟩ := p.edge.mp e
  refine ⟨⟨k,y,z',rfl,h,t⟩,k,z',rfl,?_⟩
  rw [← map_at s.map t]
  exact s.order _ _ (pair_domain s.map t).1 b r

end IU13B2.Dyadic.InternalTree.Loom
