import B2OwnSurveyConsult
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


theorem surveyBank.compare (r : surveyBank V κ H X s K R D)
    (h : Inaccessible V κ) (v : levels V κ H) (u : V.sub J κ)
    (i₀ : V.mem i J) (c₀ : shiftClosed V i) (l : V.mem V.omega i)
    (low : V.sub Y (V.app H i)) (empty : V.mem V.empty Y)
    (code : V.mem c (V.app H i)) (k : rankAgreement V H D J)
    (w : V.mem m V.omega) (nw : V.mem n V.omega)
    (g : markedTuple V J i n z) (g' : markedTuple V J i n t₀)
    (y : V.mem j J) (y' : V.mem j' J) (d : ¬V.mem j i) (d' : ¬V.mem j' i)
    (end₁ : ∀ x, V.mem x n → V.mem (V.app z x) j)
    (end₂ : ∀ x, V.mem x n → V.mem (V.app t₀ x) j')
    (am : V.Map a V.omega U) (bm : V.Map b V.omega W)
    (aa : V.mem a (V.app H κ)) (bb : V.mem b (V.app H κ))
    (pa : paddedMap V m a) (pb : paddedMap V m b)
    (mix : ∀ x, V.mem x m → (V.app a x = V.app b x ∧ V.mem (V.app a x) Y) ∨
      ∃ z₀, V.mem z₀ n ∧ V.app a x = V.app z z₀ ∧ V.app b x = V.app t₀ z₀) :
    roomAnswer V X s j c a ↔ roomAnswer V X s j' c b := by
  obtain ⟨Q,q,same⟩ := maskFits.make w am bm g.1 g'.1 mix
  obtain ⟨P,p,f,f'⟩ := same.fixed w empty am q
  have key := c₀.key v h.1.1 (u _ i₀) l w nw low p q code
  have o := v.mono h.1.1 (at_top _ _) (u _ i₀) _ code
  have a₁ := g.append y d end₁ nw
  have b₁ := g'.append y' d' end₂ nw
  exact r.matching u i₀ nw key a₁ b₁
    ((f.append g.1 y).read p q w am pa a₁.1) (recordAdd.read.mpr (.inr ⟨rfl,rfl⟩))
    ((f'.append g'.1 y').read p q w bm pb b₁.1) (recordAdd.read.mpr (.inr ⟨rfl,rfl⟩))
    (rankOrdered h v _ _ o aa) (rankOrdered h v _ _ o bb) h.1.1 v k

end IU13B2.Dyadic.InternalTree.Loom
