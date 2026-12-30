import B2OwnShiftDiffer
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


structure wordStretch (V : ZFCModel.{0}) (κ J W U N Z F A T π : V.obj) : Prop
    extends wordBook V κ J W U N Z F A where
  block : ∃ f, orderedBlock V V.omegaOne J f
  map : V.Map π U T
  onto : V.Onto π U T
  tr : V.isTrans T
  equal : ∀ X H x y a b, blockPlacement V X J H → wordSample V U Z F X H x a →
    wordSample V U Z F X H y b → (V.app π x = V.app π y ↔ a = b)
  edge : ∀ X H x y a b, blockPlacement V X J H → wordSample V U Z F X H x a →
    wordSample V U Z F X H y b → (V.mem (V.app π x) (V.app π y) ↔ V.mem a b)

theorem omegaOneGood.stretch (p : omegaOneGood V κ) (h : Inaccessible V κ)
    (v : levels V κ H) (m : V.Map f κ κ) (b : V.mem β κ)
    (s : V.AtMost A β) (l : wordIndexed V κ W A)
    (k : distinguishes V D) (q : actsOnWords V κ W A D) (E : V.obj) :
    ∃ J U N Z F T π, wordStretch V κ J W U N Z F A T π ∧
      (∀ i, V.mem i J → V.mem β i ∧ V.mem V.omega i ∧ shiftClosed V i ∧ closesGraph V f i) ∧
      rankAgreement V H E J := by
  obtain ⟨J,g,u,d,z,w,t⟩ := p.words (W := W) h v m b s E
  obtain ⟨U,N,Z,F,r⟩ := wordBook.make h.1.1 u l
  obtain ⟨R,j⟩ := wordPred.build V J Z F U
  obtain ⟨T,π,c⟩ := r.towordSystem.collapse h.1.1 d j
  have a := r.stable w
  have i := r.towordSystem.congruent h.1.1 d a (r.separated q k) j
  refine ⟨J,U,N,Z,F,T,π,⟨r,⟨g,d⟩,c.map,c.onto,c.tr,?_,?_⟩,z,t⟩
  · exact fun _ _ _ _ _ _ => r.reflect d a j q k c
  exact fun _ _ _ _ _ _ y x₁ x₂ =>
    (c.membership i x₁.code x₂.code).trans (a.at_sample j y x₁ x₂)

end IU13B2.Dyadic.InternalTree.Loom
