import B2OwnSurveyBlock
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


theorem surveyed.horizontal (p : surveyed V κ H β B X s J)
    (w : V.mem i J) (y : V.mem j J) (r : V.mem i j)
    (q : V.mem c (s 0)) (d₀ : V.mem m V.omega) (n₀ : V.mem n V.omega)
    (g : markedTuple V J i n z) (g' : markedTuple V J i n t₀)
    (l : ∀ x, V.mem x n → V.mem (V.app z x) j)
    (l' : ∀ x, V.mem x n → V.mem (V.app t₀ x) j)
    (am : V.Map a V.omega U) (bm : V.Map b V.omega U) (a₀ : V.mem a X) (b₀ : V.mem b X)
    (pa : paddedMap V m a) (pb : paddedMap V m b)
    (mix : ∀ x, V.mem x m → (V.app a x = V.app b x ∧ V.mem (V.app a x) i) ∨
      ∃ z₀, V.mem z₀ n ∧ V.app a x = V.app z z₀ ∧ V.app b x = V.app t₀ z₀) :
    roomAnswer V X s j c a ↔ roomAnswer V X s j c b := by
  have o := p.card.1.1
  obtain ⟨_,_,_,R,k⟩ := p.bank
  obtain ⟨_,ω,t⟩ := p.above _ w
  have d : ¬ V.mem j i := fun m => no_self_at _ ((ord_mem o (p.sub _ y)).1 _ r _ m)
  exact R.compare p.card p.ranks p.sub w t ω (p.ranks.ordinals o (below_top (p.sub _ w)))
    ((ord_mem o (p.sub _ w)).1 _ ω _ V.laws.infinity.1.1) (p.code w q) k d₀ n₀
    g g' y y d d l l' am bm (p.within _ a₀) (p.within _ b₀) pa pb mix

end IU13B2.Dyadic.InternalTree.Loom
