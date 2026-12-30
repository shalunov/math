import B2FinitePalette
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

theorem coloredRange (m : V.Map f W X) :
    ∃ Z, V.sub Z X ∧ V.Map f W Z ∧ V.Onto f W Z := by
  obtain ⟨Z,h⟩ := V.cut X (push f (V.env W))
    (fun s => ∃ i, V.mem i (s 2) ∧ V.atPair (s 1) i (s 0)) (by int16410)
  change ∀ z, V.mem z Z ↔ V.mem z X ∧ ∃ i, V.mem i W ∧ V.atPair f i z at h
  refine ⟨Z,fun _ k => ((h _).mp k).1,
    ⟨m.1,fun i k => ⟨(h _).mpr ⟨(m.2 _ k).1,i,k,(m.2 _ k).2⟩,(m.2 _ k).2⟩⟩,?_⟩
  intro z t
  obtain ⟨_,i,b,u⟩ := (h _).mp t
  exact ⟨i,b,map_at m u⟩

theorem countColors (M : Presentation O) (γ T a b : V.obj) (c : Count V ξ) :
    ∃ Y, Count V Y ∧ ∀ n w D, V.mem n V.omega → V.Map w n ξ →
      rankColor M γ T a b w D → V.mem D Y := by
  obtain ⟨W,t,k⟩ := stripWords.count c
  obtain ⟨f,m,u⟩ := rankColor.map M γ T a b W
  obtain ⟨Y,_,r,o⟩ := coloredRange m
  refine ⟨Y,ZFCModel.trans (Fragment.size_of_range r o) t,?_⟩
  intro n w D i h l
  have z := k w n i h
  rw [l.unique (u _ z)]
  exact (r.2 _ z).1

theorem pairColors (M : Presentation O) (γ T U a b : V.obj) (c : Count V ξ) :
    ∃ Y, Count V Y ∧ ∀ n w D, V.mem n V.omega → V.Map w n ξ →
      (rankColor M γ T a b w D ∨ rankColor M γ U a b w D) → V.mem D Y := by
  obtain ⟨Z,z,h⟩ := countColors M γ T a b c
  obtain ⟨X,t,k⟩ := countColors M γ U a b c
  obtain ⟨Y,y,e⟩ := count_union z t
  exact ⟨Y,y,fun n w D i s₁ v =>
    (e _).mpr (v.imp (h n w D i s₁) (k n w D i s₁))⟩

end IU13B2.Dyadic.InternalTree.Loom
