import B2OwnSlicePlan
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


theorem realizedWords.in_slice {ops : List V.obj} (r : realizedWords V κ H β A J U N Z F T π L ops)
    (a : V.sub κ X) (l : wordSlice V J U Z F T π X Y)
    (v : levels V κ H) (m : V.mem γ β)
    (g : ∀ i, V.mem i J → V.mem γ i) (b : V.mem β κ) (d : V.mem i κ) :
    V.mem (V.app π (V.app L i)) Y ∧ V.mem γ (V.app π (V.app L i)) := by
  obtain ⟨x,p,k⟩ := r.constants γ (v.ordinals r.ord (below_top b) _ m)
  obtain ⟨_,_,_,f,z⟩ := r.towordStretch.one (r.letters.map.2 _ d).1
  have j := (pair_domain f.map (r.letters.read _ d _ _ _ f z)).2
  have t := (r.edge _ _ _ _ _ _ f (r.towordStretch.base_sample p _ _) z).mpr (g _ j)
  exact ⟨(l.2 _ _ _ _ f z).mpr (a _ (r.sub _ j)),k ▸ t⟩

structure roomStretch (V : ZFCModel.{0}) (κ H γ B X Y K J U N Z F T π L A : V.obj)
    (s t : Nat → V.obj) (tests : List Formula) : Prop
    extends wordStretch V κ J (V.app H κ) U N Z F A T π where
  old : markedRoom V B X s K
  new : markedRoom V B Y s K
  slice : wordSlice V J U Z F T π X Y
  slots : constantTerms V U N Z F π t s
  letters : wordLetters V κ J U Z F L
  rows : containsRows V κ (V.app H κ) A
  fixed : ∀ x, V.mem x (V.app H γ) → ∃ a, baseWord V U V.empty N Z F a x ∧ V.app π a = x
  high : ∀ i, V.mem i κ → V.mem (V.app π (V.app L i)) Y ∧
    V.mem γ (V.app π (V.app L i)) ∧ V.mem (V.app π (V.app L i)) κ
  test : ∀ φ ∈ tests, termCorrect V κ J U Z F π X Y φ

end IU13B2.Dyadic.InternalTree.Loom
