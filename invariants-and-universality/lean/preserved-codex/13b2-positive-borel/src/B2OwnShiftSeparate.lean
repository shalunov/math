import B2OwnShiftStable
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


/-- Pointwise action of a set-coded operation. -/
def actsOnWords (V : ZFCModel.{0}) (κ W A R : V.obj) :=
  ∀ n f g, V.mem n V.omega → V.mem f A → V.mem g A →
    wordOperation V κ W n f → wordOperation V κ W n g →
      ∃ h, V.mem h A ∧ wordOperation V κ W n h ∧ ∀ t, risingTuple V n κ t →
        V.atPair R (V.ordered (V.app f t) (V.app g t)) (V.app h t)

theorem wordBook.act (r : wordBook V κ J W U N Z F A)
    (p : actsOnWords V κ W A R) (d : blockPlacement V Y J H)
    (u : wordSample V U Z F Y H x a) (v : wordSample V U Z F Y H y b) :
    ∃ z c, wordSample V U Z F Y H z c ∧ V.atPair R (V.ordered a b) c := by
  obtain ⟨X,n,z,t⟩ := r.towordSystem.joint r.ord u.code v.code
  obtain ⟨f,f₀,f₁,f₂⟩ := r.reindex u.code t.finite.1 t.width t.row t.onto t.left
  obtain ⟨g,g₀,g₁,g₂⟩ := r.reindex v.code t.finite.1 t.width t.row t.onto t.right
  obtain ⟨h,h₀,h₁,h₂⟩ := p _ _ _ t.width f₀ g₀ f₁ g₁
  have l := t.least _ u.cover v.cover
  obtain ⟨q,m,c,j⟩ := d.pull (t.row.widen l)
  obtain ⟨z',u'⟩ := r.buildAt t.width t.row t.finite.1 h₀ h₁ l m c
  have y' := h₂ _ (m.widen r.sub)
  rw [f₂ _ _ _ _ l d u.read m j,g₂ _ _ _ _ l d v.read m j] at y'
  exact ⟨_,_,u',y'⟩

theorem wordBook.separated (r : wordBook V κ J W U N Z F A)
    (p : actsOnWords V κ W A R)
    (q : ∀ a b c, V.atPair R (V.ordered a b) c → a ≠ b → ¬(V.mem c a ↔ V.mem c b)) :
    wordSeparated V J U Z F := by
  intro Y H x y a b d u v n
  obtain ⟨z,c,s,m⟩ := r.act p d u v
  exact ⟨z,c,s,q _ _ _ m n⟩

end IU13B2.Dyadic.InternalTree.Loom
