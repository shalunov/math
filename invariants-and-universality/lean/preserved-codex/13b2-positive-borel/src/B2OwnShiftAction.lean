import B2OwnShiftBook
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


/-- The same symbol works in every placement covering both arguments.
Its support contains no fresh coordinate. -/
theorem wordBook.operator (r : wordBook V κ J W U N Z F A)
    (p : actsOnWords V κ W A R) (u : V.mem x U) (v : V.mem y U) :
    ∃ z, V.mem z U ∧ (∀ Y, wordCovered V Z x Y → wordCovered V Z y Y → wordCovered V Z z Y) ∧
      ∀ Y H a b c, blockPlacement V Y J H → wordSample V U Z F Y H x a →
        wordSample V U Z F Y H y b → wordSample V U Z F Y H z c →
          V.atPair R (V.ordered a b) c := by
  obtain ⟨X,n,z,t⟩ := r.towordSystem.joint r.ord u v
  obtain ⟨f,f₀,f₁,f₂⟩ := r.reindex u t.finite.1 t.width t.row t.onto t.left
  obtain ⟨g,g₀,g₁,g₂⟩ := r.reindex v t.finite.1 t.width t.row t.onto t.right
  obtain ⟨h,h₀,h₁,h₂⟩ := p _ _ _ t.width f₀ g₀ f₁ g₁
  obtain ⟨w,k,e,d,l⟩ := r.code _ _ _ t.width (t.row.widen t.finite.1) h₀ h₁
  refine ⟨w,k,?_,?_⟩
  · intro Y a b
    apply (r.towordSystem.cover k).mpr
    rw [e,d]
    exact t.row.widen (t.least _ a b)
  intro Y H a b c s x' y' z'
  have m := t.least _ x'.cover y'.cover
  obtain ⟨q,q₀,q₁,q₂⟩ := s.pull (t.row.widen m)
  have i := h₂ _ (q₀.widen r.sub)
  have j := (r.towordSystem.decode k (H := H) (T := q) (by rwa [d]) (by rwa [e])).mp z'.read
  rw [l] at j
  rwa [f₂ _ _ _ _ m s x'.read q₀ q₂,g₂ _ _ _ _ m s y'.read q₀ q₂,j] at i

end IU13B2.Dyadic.InternalTree.Loom
