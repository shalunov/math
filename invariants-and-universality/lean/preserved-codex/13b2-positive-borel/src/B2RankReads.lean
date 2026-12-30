import B2SectionArrows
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

def rankReads (V : ZFCModel.{0}) (π K J κ x y : V.obj) :=
  ∃ a X f, real V a ∧ rawInputs V π x y a ∧ observes V K a X ∧
    V.Map f V.omega κ ∧ fallsOn V J X f

theorem observes.real (o : observes V K a X) : IU13B.ModelBT.Wadge.real V X :=
  (V.laws.power_spec _ _).mpr fun i h => ((o i).mp h).1

theorem signedBody.read {p : V.obj → V.obj → Prop} (b : signedBody V π Y Q p)
    (w : words V F) (m : V.Map d F V.omega) (l : V.InjOn d F)
    (c : recordedStems V F d Y Q K) (e : sectionArrows V F d J)
    (s : V.sub V.omegaOne κ) (rx : real V x) (ry : real V y) :
    p x y ↔ rankReads V π K J κ x y := by
  rw [b.2.2 x y rx ry]
  constructor
  · rintro ⟨a,ar,input,none⟩
    obtain ⟨X,obs⟩ := observe_set V K a
    have code := c.sectionAt obs
    have nb := mt (closedSectionTree_branch w m l b.1 b.2.1 ar code).mp none
    obtain ⟨f,fm,fall⟩ := encode_section_rank w m l (closedSectionTree_valid w m l code)
      obs.real nb s
    exact ⟨a,X,f,ar,input,obs,fm,(e.ranks obs.real).mpr fall⟩
  · rintro ⟨a,X,f,ar,input,obs,fm,fall⟩
    exact ⟨a,ar,input,mt (closedSectionTree_branch w m l b.1 b.2.1 ar
      (c.sectionAt obs)).mpr (((e.ranks obs.real).mp fall).reject w m fm)⟩

end IU13B2.Dyadic.InternalTree.Loom
