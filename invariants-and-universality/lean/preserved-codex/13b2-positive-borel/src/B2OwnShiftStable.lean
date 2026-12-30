import B2OwnShiftReindex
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


def wordAgreement (V : ZFCModel.{0}) (κ J W A : V.obj) :=
  ∀ n t u f g, V.mem n V.omega → risingTuple V n J t → risingTuple V n J u →
    V.mem f A → V.mem g A → wordOperation V κ W n f → wordOperation V κ W n g →
      (V.mem (V.app f t) (V.app g t) ↔ V.mem (V.app f u) (V.app g u))

theorem wordBook.stable (r : wordBook V κ J W U N Z F A) (w : wordAgreement V κ J W A) :
    wordStable V J U Z F := by
  intro Y H x y a b d u v e Y' H' a' b' d' h k i j
  obtain ⟨X,n,z,t⟩ := r.towordSystem.joint r.ord u.code v.code
  obtain ⟨f,f₀,f₁,f₂⟩ := r.reindex u.code t.finite.1 t.width t.row t.onto t.left
  obtain ⟨g,g₀,g₁,g₂⟩ := r.reindex v.code t.finite.1 t.width t.row t.onto t.right
  have l := t.least _ u.cover v.cover
  have l' := t.least _ h k
  obtain ⟨q,m,_,p⟩ := d.pull (t.row.widen l)
  have d'' := wordOrdered.iff.mp d'
  obtain ⟨q',m',_,p'⟩ := d''.pull (t.row.widen l')
  have z' := w _ _ _ _ _ t.width m m' f₀ g₀ f₁ g₁
  rw [f₂ _ _ _ _ l d u.read m p,g₂ _ _ _ _ l d v.read m p,
    f₂ _ _ _ _ l' d'' i m' p',g₂ _ _ _ _ l' d'' j m' p'] at z'
  exact z'.mp e

end IU13B2.Dyadic.InternalTree.Loom
