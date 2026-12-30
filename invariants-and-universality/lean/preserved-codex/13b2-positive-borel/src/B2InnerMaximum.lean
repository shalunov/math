import B2InnerCovers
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

structure totalCover (V : ZFCModel.{0}) (γ T x y A θ G : V.obj) : Prop where
  sound : heightCover V γ T x y A θ G
  add : ∀ u, V.mem u A → ∀ α, V.mem α θ →
    (∀ v, V.mem v A → linkedAt V V.omega γ T x y u v →
      ∃ β, V.mem β α ∧ V.atPair G v β) → V.atPair G u α

theorem SharpActualInnerZF.maximum (h : SharpActualInnerZF V ℐ)
    (g₀ : ℐ γ) (t₀ : ℐ T) (u : ℐ x) (v : ℐ y) (a : ℐ A) (o : ℐ θ) :
    ∃ G, ℐ G ∧ totalCover V γ T x y A θ G := by
  obtain ⟨Y,j,p⟩ := h.pairs a o
  obtain ⟨C,c,d⟩ := h.covers g₀ t₀ u v a o j
  let G := V.sUnion C
  have gc : ℐ G := h.union C c
  have q : V.sub G Y := by
    intro z l
    obtain ⟨W,i,r⟩ := (V.laws.union_spec _ _).mp l
    exact ((d W).mp i).2.1 _ r
  have e : heightCover V γ T x y A θ G := by
    intro w wa α r m z i l
    obtain ⟨W,j₀,k⟩ := (V.laws.union_spec _ _).mp m
    obtain ⟨b,r',k'⟩ := ((d W).mp j₀).2.2 w wa α r k z i l
    exact ⟨b,r',(V.laws.union_spec _ _).mpr ⟨W,j₀,k'⟩⟩
  refine ⟨G,gc,e,?_⟩
  intro w wa α z l
  let b := V.ordered w α
  have by' := p _ _ wa z
  have bc : ℐ b := h.transitive _ _ j by'
  have ins : ℐ (stockJoin V G (V.singleton b)) := h.stock gc (h.pair _ _ bc bc)
  have sy : V.sub (stockJoin V G (V.singleton b)) Y := by
    intro r k
    rcases stockJoin.mem.mp k with s'|s'
    · exact q _ s'
    have eq : r = b := ((V.laws.pair_spec _ _ _).mp s').elim id id
    exact eq.symm ▸ by'
  have y' := (d _).mpr ⟨ins,sy,e.widen l⟩
  exact (V.laws.union_spec _ _).mpr ⟨_,y',stockJoin.mem.mpr
    (.inr ((V.laws.pair_spec _ _ _).mpr (.inl rfl)))⟩


end IU13B2.Dyadic.InternalTree.Loom
