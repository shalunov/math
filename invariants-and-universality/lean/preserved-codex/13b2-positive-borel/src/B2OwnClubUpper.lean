import B2OwnClubSlots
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


theorem omegaOneGood.upper (p : omegaOneGood V κ) (h : Inaccessible V κ)
    (a : V.mem i κ) (b : V.mem j κ) :
    ∃ k, V.mem k κ ∧ V.mem i k ∧ V.mem j k := by
  have o := h.1.1
  rcases o.2.2 _ _ a b with y|y|y
  · obtain ⟨k,r,d,_⟩ := p.above h a
    exact ⟨k,r,d,y ▸ d⟩
  · obtain ⟨k,r,d,_⟩ := p.above h b
    exact ⟨k,r,o.2.1 _ r _ d _ y,d⟩
  obtain ⟨k,r,d,_⟩ := p.above h a
  exact ⟨k,r,d,o.2.1 _ r _ d _ y⟩

theorem shiftClosed.later (c : shiftClosed V i) (o : V.Ordinal i) (u : V.mem V.omega i)
    (a : V.mem j i) : ∃ k, V.mem k i ∧ V.mem j k := by
  have b := V.laws.infinity.1.1
  rcases o.2.2 _ _ (o.1 _ u _ b) a with r|r|r
  · exact ⟨_,u,r ▸ b⟩
  · obtain ⟨y,w,_,p⟩ := c _ a _ a
    exact ⟨y,w,p.contains r⟩
  exact ⟨_,u,V.omega_ord.1 _ b _ r⟩

theorem shiftClosed.nextRank (c : shiftClosed V i) (o : V.Ordinal κ) (u : V.mem V.omega i)
    (a : V.mem i κ) (v : levels V κ H) (b : V.mem x (V.app H i)) :
    ∃ k, V.mem k i ∧ V.mem x (V.app H k) := by
  obtain ⟨j,d,r⟩ := (v.2 _ (below_top a) _).mp b
  obtain ⟨k,w,z⟩ := c.later (ord_mem o a) u d
  exact ⟨k,w,(v.2 _ (below_top (o.1 _ a _ w)) _).mpr ⟨j,z,r⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
