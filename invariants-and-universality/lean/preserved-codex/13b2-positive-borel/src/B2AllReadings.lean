import B2ExactFork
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

def trueHeight (M : Presentation O) (γ T a b r w α : V.obj) :=
  ∀ {G : Set V.obj} (g : Generic O G), r ∈ G →
    leastHeight (extension M g) (extension M g).omega (check M g γ) (check M g T)
      (g.name a) (g.name b) (check M g w) (check M g α)

theorem settles.true_height (h : settles M γ T a b p w α) :
    trueHeight M γ T a b p w α :=
  fun {_} g l => (settles.truth M g).mpr ⟨p,l,h⟩

theorem trueHeight.later (h : trueHeight M γ T a b p w α) (g : Generic O S) (t : p ∈ S)
    (e : Inclusion (extension M g) N₀) :
    leastHeight N₀ N₀.omega (e.j (check M g γ)) (e.j (check M g T))
      (e.j (g.name a)) (e.j (g.name b)) (e.j (check M g w)) (e.j (check M g α)) :=
  (h g t).image e

theorem trueHeight.below (h : trueHeight M γ T a b p w α)
    (l : IU11121.Forcing.Refines O q p) : trueHeight M γ T a b q w α :=
  fun {_} g x => h g (g.weaker _ x _ l)

theorem trueHeight.unique [Countable V.obj] (h : trueHeight M γ T a b p w α)
    (k : trueHeight M γ T a b p w β) (v : O.valid p) : α = β := by
  obtain ⟨_,g,m⟩ := generate O v
  exact (checkInclusion M g).inj _ _ ((h g m).unique (k g m))

theorem bitFork.fixed {t₁ t₂ : V.obj} (h : bitFork M q b t₁ t₂) :
    ∃ i, V.mem i V.omega ∧
      (∀ {G : Set V.obj} (g : Generic O G), t₁ ∈ G → g.mem (check M g i) (g.name b)) ∧
      (∀ {G : Set V.obj} (g : Generic O G), t₂ ∈ G → ¬g.mem (check M g i) (g.name b)) := by
  obtain ⟨_,_,i,u,j,k,m,n⟩ := h
  refine ⟨i,j,fun {_} g p => (wantsBit.read M g b i).mpr ⟨_,p,_,k,m⟩,?_⟩
  intro S g p t
  rw [check_eq M g k] at t
  let z := push u (V.env b)
  obtain ⟨x,v,w'⟩ := (g.truth z (.mem 0 1)).mp t
  obtain ⟨y,_,d,e⟩ := g.directed _ p _ v
  exact n y d ((interpret_iff M (.mem 0 1) z e.1).mpr (IU11121.Forcing.monotone _ _ _ w' e))


end IU13B2.Dyadic.InternalTree.Loom
