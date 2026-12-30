import B2OwnAlgebraLetter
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


structure wordLetters (V : ZFCModel.{0}) (κ J U Z F L : V.obj) : Prop where
  map : V.Map L κ U
  cover : ∀ i, V.mem i κ → ∀ X, wordCovered V Z (V.app L i) X ↔ V.mem i X
  read : ∀ i, V.mem i κ → ∀ X H a, blockPlacement V X J H →
    wordSample V U Z F X H (V.app L i) a → V.atPair H i a

theorem wordStretch.indices (r : wordStretch V κ J W U N Z F A T π)
    (a : containsRows V κ W A) (d : actsOnWords V κ W A R) (k : readsFirst V R) :
    ∃ L, wordLetters V κ J U Z F L := by
  obtain ⟨f,u,m,y⟩ := a.first d k
  obtain ⟨L,l,w⟩ := r.letters u m
  obtain ⟨_,s⟩ := r.supports
  obtain ⟨_,g⟩ := r.symbols
  refine ⟨L,l,?_,?_⟩
  · intro i t X
    obtain ⟨z,h,q,_,e,_⟩ := w _ t
    refine ⟨fun c => c _ e _ _ q,?_⟩
    intro j z' e' p b v
    rw [(map_at s e').symm.trans (map_at s e)] at v
    rw [oneSlot (pair_domain h v).1] at v
    exact ((map_at h q).symm.trans (map_at h v)) ▸ j
  intro i t X H b p c
  obtain ⟨z,h,q,k',e,n⟩ := w _ t
  have e₁ := map_at r.widths k'
  have e₂ := map_at s e
  have e₃ := map_at g n
  have z' := (r.towordSystem.cover c.code).mp c.cover
  rw [e₁,e₂] at z'
  obtain ⟨v,b',o,j⟩ := p.pull z'
  have b₀ := (r.towordSystem.decode c.code (H := H) (T := v) (by rwa [e₂]) (by rwa [e₁])).mp c.read
  rw [e₃,y _ (b'.widen r.sub),j _ (at_top _ _),map_at h q] at b₀
  exact b₀ ▸ (p.map.2 _ (c.cover _ e _ _ q)).2

end IU13B2.Dyadic.InternalTree.Loom
