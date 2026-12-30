import B2OldLinks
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

theorem tightHeight.image (ι : Inclusion V N₀) (h : tightHeight V γ T x y A θ f) :
    tightHeight N₀ (ι.j γ) (ι.j T) (ι.j x) (ι.j y) (ι.j A) (ι.j θ) (ι.j f) := by
  refine ⟨ord_image ι h.ord,lift_map ι h.graph,?_,?_,?_⟩
  · intro u v t
    obtain ⟨a,b,rfl,rfl,l⟩ := t.preimage ι
    obtain ⟨p,q⟩ := h.bound _ _ l
    exact ⟨(ι.mem _ _).mpr p,(ι.mem _ _).mpr q⟩
  · intro u v t
    obtain ⟨a,b,rfl,rfl,l⟩ := t.preimage ι
    obtain ⟨p,q⟩ := h.bound _ _ l
    rw [lift_app ι h.graph p,lift_app ι h.graph q]
    exact (ι.mem _ _).mpr (h.strict _ _ l)
  intro u v β b
  obtain ⟨a,p,rfl⟩ := (ι.members _ _).mp v
  rw [lift_app ι h.graph p] at b
  obtain ⟨z,k,rfl⟩ := (ι.members _ _).mp b
  obtain ⟨w,e,r⟩ := h.cofinal _ p _ k
  refine ⟨_,e.lift ι,?_⟩
  rw [lift_app ι h.graph (h.bound _ _ e).2]
  exact mt (ι.mem _ _).mp r

theorem leastHeight.image (ι : Inclusion V N₀) (h : leastHeight V V.omega γ T x y w α) :
    leastHeight N₀ N₀.omega (ι.j γ) (ι.j T) (ι.j x) (ι.j y) (ι.j w) (ι.j α) := by
  obtain ⟨A,θ,f,l,p,rfl⟩ := h.diagram
  rw [←lift_app ι l.graph p]
  exact (l.tight.image ι).reads ((ι.mem _ _).mpr p)

theorem leastHeight.compare (ι : Inclusion V N₀) (h : leastHeight V V.omega γ T x y w α)
    (k : leastHeight N₀ N₀.omega (ι.j γ) (ι.j T) (ι.j x) (ι.j y) (ι.j w) α') :
    ι.j α = α' := (h.image ι).unique k


end IU13B2.Dyadic.InternalTree.Loom
