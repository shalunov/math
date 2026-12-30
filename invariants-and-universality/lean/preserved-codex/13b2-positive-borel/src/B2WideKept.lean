import B2WideSupportCut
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



def protectedRank (V : ZFCModel.{0}) (W ℓ : V.obj) := V.adjoin (V.app W ℓ) ℓ

theorem protectedRank.trans (v : levels V δ W) (o : V.Ordinal δ) (b : V.mem ℓ δ) :
    V.isTrans (protectedRank V W ℓ) := by
  intro x r y t
  apply (V.adjoin_iff _ _ _).mpr
  left
  rcases (V.adjoin_iff _ _ _).mp r with a|rfl
  · exact v.trans o (below_top b) _ a _ t
  exact v.ordinals o (below_top b) _ t

theorem protectedRank.size (v : levels V δ W) (o : V.Ordinal δ) (b : V.mem β δ)
    (h : Inaccessible V β) (l : V.mem ℓ β) : V.AtMost (protectedRank V W ℓ) β := by
  obtain ⟨H,v'⟩ := v.restrict o b
  have m := column_level v' l
  have r := v'.ordinals h.1.1 (at_top _ _) _ l
  rw [← v.agree v' o (below_top b) (below_top l)] at m
  obtain ⟨k,kb,s'⟩ := rank_member_small h v' (rank_union_mem h v'
    (rank_pair_mem h v' m (rank_pair_mem h v' r r)))
  exact ZFCModel.trans s' (sub_bound (h.1.1.1 _ kb))

theorem protectedRank.cover (p : stageLevel V X α D) (o : V.Ordinal α)
    (l : V.mem ℓ α) (a : V.sub (V.app W ℓ) X)
    (v : levels V δ W) (k : V.Ordinal δ) (b : V.mem ℓ δ)
    (t : V.isTrans X) (w : V.mem α X) : V.sub (protectedRank V W ℓ) D := by
  intro x m
  rcases (V.adjoin_iff _ _ _).mp m with r|rfl
  · exact p.includeRank o l a v k b _ r
  exact p.ordinalSub o t w _ l

end IU13B2.Dyadic.InternalTree.Loom
