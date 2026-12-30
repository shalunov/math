import B2UpperRowsBound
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


theorem scaleLadder.rows {g₀ : V.obj} (h : scaleLadder V p ρ κ f)
    (v : levels V κ H) (t : V.mem V.omega κ) (d : Inaccessible V δ)
    (e : levels V δ W) (b : V.mem δ ρ) (j : V.mem δ κ)
    (k : V.mem K (V.app W δ)) (s : V.sub D K)
    (m : V.Map g₀ D (V.app H κ)) : V.mem g₀ (V.app H κ) := by
  obtain ⟨α,a,u⟩ := rank_member_small d e k
  have l := h.length.1.1.1 _ b _ a
  have r := v.mono h.height (at_top _ _) j
  rw [v.agree e h.height (below_top j) (at_top _ _)] at r
  refine h.smallSet v l (ZFCModel.trans (sizeOfGraph m) (ZFCModel.trans (sub_bound s) u)) ?_
  intro z q
  obtain ⟨x,y,rfl⟩ := m.1 _ q
  exact rank_limit_closed_ordered v h.height (rowLimit.card h.card v t).next
    (r _ (e.trans d.1.1 (at_top _ _) _ k _ (s _ y))) (m.2 _ y).1

theorem scaleLadder.contains (h : scaleLadder V p ρ κ f) (v : levels V κ H)
    (e : levels V δ W) (j : V.mem δ κ) : V.sub (V.app W δ) (V.app H κ) := by
  rw [← v.agree e h.height (below_top j) (at_top _ _)]
  exact v.mono h.height (at_top _ _) j

end IU13B2.Dyadic.InternalTree.Loom
