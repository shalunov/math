import B2OwnSliceSlots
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


def constantTerms (V : ZFCModel.{0}) (U N Z F π : V.obj) (t s : Nat → V.obj) :=
  ∀ n, baseWord V U V.empty N Z F (t n) (s n) ∧ V.app π (t n) = s n

theorem constantTerms.read (c : constantTerms V U N Z F π t s)
    (r : wordStretch V κ J W U N Z F A T π) (Y K : V.obj) :
    termReading V U Z F Y K t s := fun n => r.base_sample (c n).1 _ _

theorem constantTerms.context (c : constantTerms V U N Z F π t s)
    (r : wordStretch V κ J W U N Z F A T π) :
    wordContext V κ Z t := by
  obtain ⟨X,d,_⟩ := r.towordSystem.support (c 0).1.1
  exact ⟨X,d,fun n => (c.read r X V.empty n).cover⟩

theorem constantTerms.lift (c : constantTerms V U N Z F π t s)
    (r : wordStretch V κ J W U N Z F A T π) (l : wordSlice V J U Z F T π X Y)
    (m : ∀ n, V.mem (s n) X) :
    (∀ n, V.mem (s n) Y) ∧ ∀ φ, termCorrect V κ J U Z F π X Y φ →
      (sharpClassSat V.mem (fun z => V.mem z X) s φ ↔
       sharpClassSat V.mem (fun z => V.mem z Y) s φ) := by
  obtain ⟨D,g,_,p,_⟩ := r.one (c 0).1.1
  have a := c.read r D g
  refine ⟨?_,?_⟩
  · intro n
    exact (c n).2 ▸ (l.2 _ _ _ _ p (a n)).mpr (m n)
  intro φ u
  have e := u _ _ _ _ p (c.context r) a
  rwa [show (fun n => V.app π (t n)) = s by funext n; exact (c n).2] at e

end IU13B2.Dyadic.InternalTree.Loom
