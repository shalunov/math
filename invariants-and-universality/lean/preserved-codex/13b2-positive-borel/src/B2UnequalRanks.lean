import B2DenseLink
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

def rankSplit (M : Presentation O) (γ T a b q w : V.obj) :=
  ∃ r s α β, IU11121.Forcing.Refines O r q ∧ IU11121.Forcing.Refines O s q ∧
    settles M γ T a b r w α ∧ settles M γ T a b s w β ∧ α ≠ β ∧
    ¬∃ t, IU11121.Forcing.Refines O t r ∧ IU11121.Forcing.Refines O t s

theorem blankSection.split_rank [Countable V.obj] (l : blankSection M γ T a b p)
    (i : V.mem n V.omega) (v : V.Map w n γ) (u : IU11121.Forcing.Refines O q p)
    (h : ∀ α, ¬denseHeight M γ T a b q w α) :
    rankSplit M γ T a b q w := by
  obtain ⟨D,r⟩ := rankColor.make M γ T a b w
  obtain ⟨t,b₀,j⟩ := r.dense i v l u
  obtain ⟨_,α,g'⟩ := (r _).mp j
  by_contra k
  apply h α
  intro y z
  have d := (M.edge _ _).mp z
  obtain ⟨s,u₀,h₀⟩ := r.dense i v l (d.trans u)
  obtain ⟨_,β,e'⟩ := (r _).mp h₀
  have eq : α = β := by
    by_contra ne
    apply k
    refine ⟨_,_,_,_,b₀,u₀.trans d,g',e',ne,?_⟩
    rintro ⟨_,a₁,a₂⟩
    exact ne (g'.coherent e' a₁ a₂)
  exact ⟨s,(M.edge _ _).mpr u₀,eq.symm ▸ e'⟩

theorem rankSplit.no_settle [Countable V.obj] (h : rankSplit M γ T a b q w) :
    ¬∃ α, settles M γ T a b q w α := by
  obtain ⟨r,s,α,β,t,u,c,d,n,_⟩ := h
  rintro ⟨x,p⟩
  exact n ((c.coherent p ⟨t.1,t.1,O.refl _ t.1⟩ t).trans
    (d.coherent p ⟨u.1,u.1,O.refl _ u.1⟩ u).symm)


end IU13B2.Dyadic.InternalTree.Loom
