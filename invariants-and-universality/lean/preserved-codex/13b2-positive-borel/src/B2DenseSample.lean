import B2SampleExclusion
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

def denseColor (_M : Presentation O) (p D : V.obj) :=
  ∀ q, IU11121.Forcing.Refines O q p → ∃ r, IU11121.Forcing.Refines O r q ∧ V.mem r D

theorem denseColor.trim (M : Presentation O) (p Y : V.obj) (c : Count V Y) :
    ∃ Z, Count V Z ∧ coneList M p Z ∧ ∀ D, V.mem D Y → denseColor M p D → V.mem D Z := by
  obtain ⟨Z,t⟩ := V.cut Y (push M.edges (V.env p))
    (fun s => ∀ q, V.atPair (s 1) q (s 2) → ∃ r, V.atPair (s 1) r q ∧ V.mem r (s 0))
    (by int16410)
  change ∀ D, V.mem D Z ↔ V.mem D Y ∧
    ∀ q, V.atPair M.edges q p → ∃ r, V.atPair M.edges r q ∧ V.mem r D at t
  simp only [M.edge] at t
  exact ⟨Z,ZFCModel.trans (sub_bound (fun _ a => ((t _).mp a).1)) c,
    fun _ a => ((t _).mp a).2,fun _ a h => (t _).mpr ⟨a,h⟩⟩

def escapesList (M : Presentation O) (γ T x b Y f : V.obj) :=
  ∃ n w D, V.mem n V.omega ∧ V.Map w n γ ∧ V.sub w f ∧
    rankColor M γ T (oldLabel M x) b w D ∧ ¬ V.mem D Y

theorem groundEscape [Countable V.obj] (M : Presentation O) (v : O.valid p)
    (c : Count V Y) (b : V.obj) :
    ∃ y, real V y ∧ ∀ γ T x f, blankSection M γ T (oldLabel M x) b p →
      V.Map f V.omega γ →
      (∀ n, V.mem n V.omega → ∃ w, V.Map w n γ ∧ V.sub w f ∧ sectionEntry V T x y n w) →
        escapesList M γ T x b Y f := by
  obtain ⟨Z,s₁,s₂,h⟩ := denseColor.trim M p Y c
  obtain ⟨y,u,k⟩ := s₂.omits v s₁ b
  refine ⟨y,u,?_⟩
  intro γ T x f l a t
  by_contra r
  apply k γ T x
  refine ⟨f,a,?_⟩
  intro n i
  obtain ⟨w,e,z,m⟩ := t _ i
  obtain ⟨D,d⟩ := rankColor.make M γ T (oldLabel M x) b w
  have dy : V.mem D Y := Classical.byContradiction fun j => r ⟨n,w,D,i,e,z,d,j⟩
  exact ⟨w,D,⟨i,((sectionLevels.read V T x y).2 _ i _).mpr m,e⟩,z,
    h _ dy (fun _ a₀ => d.dense i e l a₀),d⟩

end IU13B2.Dyadic.InternalTree.Loom
