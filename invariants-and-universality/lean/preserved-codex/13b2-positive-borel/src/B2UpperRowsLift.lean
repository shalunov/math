import B2UpperRowsMaps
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


structure carrierRows (V : ZFCModel.{0}) (X K : V.obj) : Prop where
  tr : V.isTrans X
  domain : V.mem K X
  pair : ∀ {x y}, V.mem x X → V.mem y X → V.mem (V.pair x y) X
  rows : ∀ {D g}, V.sub D K → V.Map g D X → V.mem g X

theorem scaleLadder.stock (h : scaleLadder V p ρ κ f)
    (v : levels V κ H) (d : Inaccessible V δ)
    (e : levels V δ W) (b : V.mem δ ρ) (j : V.mem δ κ)
    (k : V.mem K (V.app W δ)) : carrierRows V (V.app H κ) K := by
  have t := h.height.1 _ j _ d.2.1
  have r := v.trans h.height (at_top _ _)
  refine ⟨r,h.contains v e j _ k,?_,fun s m => h.rows v t d e b j k s m⟩
  intro x y u w
  exact r _ (rank_limit_closed_ordered v h.height (rowLimit.card h.card v t).next u w)
    _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))

theorem subtreeTable.raiseRank (c : subtreeTable V (V.app H δ) K I E)
    (v : levels V δ H) (s : V.sub (V.app H δ) X) : subtreeTable V X K I E := by
  obtain ⟨P,Q,l,m,z⟩ := c.total
  have a {K P} (u : V.mem K (V.app H δ)) (l : subtreePower V (V.app H δ) K P) :
      subtreePower V X K P := by
    intro x
    rw [l]
    exact ⟨fun w => ⟨s _ w.1,w.2⟩,fun w => ⟨rank_subset_mem v u w.2,w.2⟩⟩
  exact ⟨s _ c.owns,s _ c.input,s _ c.output,_,_,a c.input l,a c.output m,z⟩

end IU13B2.Dyadic.InternalTree.Loom
