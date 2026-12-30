import B2FirstBookChildren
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

variable {C EL ER ML MR Fl Fr Bdy : V.obj}

variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)

variable (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)

variable {π₁ Q₁ s₁ : a₀.ext.obj} {B₁ L₁ : V.obj}

/- At a covered position, even arbitrarily late legal children cannot
    all be scheduled with one fixed root. This uses the actual projection
    and the very same opening for both candidates. -/
include h l symbol d₀ o dt in
theorem firstBook.selection
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)
    (st : savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ)
    (nd : V.mem ν δ)
    (orig : OriginalTreeDiagram V L₁ I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L₁ V.omega U) (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (sub : V.sub B₁ V.omega) (root : a₀.ext.Map π₁ (a₀.emb.j (V.app L₁ V.empty)) Q₁)
    (ib : V.mem v B₁)
    (pos : CopyPosition a₀.ext (a₀.emb.j L₁) (a₀.emb.j I) (a₀.emb.j J) π₁ Q₁ (a₀.emb.j v) s₁)
    (cov : seesInterval a₀.emb (V.app L₁ v) (V.app D v) s₁) :
    ∃ e m' κ', V.mem ν κ' ∧ V.mem μ κ' ∧ V.mem κ' δ ∧
      initialChild G a₀ d c X ξ τ W A₀ j i K L Q θ xx yy II JJ e m' κ' ∧
      ∀ k f r (a : issuedEdge V (V.app L₁ v) (V.app L₁ k) f),
        scheduledIssuer a₀.emb L₁ I J B₁ D v k f r π₁ Q₁ a → a.κ ≠ κ' := by
  obtain ⟨e,m',κ',hi,lo,lt,keep⟩ := h.children l symbol d₀ o dt pr st nd
  by_cases r : ∃ k f r, ∃ a : issuedEdge V (V.app L₁ v) (V.app L₁ k) f,
      scheduledIssuer a₀.emb L₁ I J B₁ D v k f r π₁ Q₁ a ∧ a.κ = κ'
  · obtain ⟨k,f,r,a,z,eq⟩ := r
    obtain ⟨e₂,m₂,κ₂,hi₂,lo₂,lt₂,keep₂⟩ := h.children l symbol d₀ o dt pr st lt
    refine ⟨e₂,m₂,κ₂,(ord_mem l.1.1.1 lt₂).1 _ hi₂ _ hi,lo₂,lt₂,keep₂,?_⟩
    intro k₂ f₂ r₂ b q eq₂
    have same := z.criticalUnique orig tr lm fw sub root ib pos cov q
    rw [eq,eq₂] at same
    exact not_self (same ▸ hi₂ : V.mem κ₂ κ₂)
  exact ⟨e,m',κ',hi,lo,lt,keep,fun k f r' a z eq => r ⟨k,f,r',a,z,eq⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
