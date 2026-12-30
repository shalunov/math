import B2OldLevels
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

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

theorem stagePattern.image (s : oldLevels ι T T₀) (lm : V.Map L V.omega U)
    (h : stagePattern V I J L π T R X W d) :
    stagePattern N₀ (ι.j I) (ι.j J) (ι.j L) (ι.j π) T₀ (ι.j R) (ι.j X) (ι.j W) (ι.j d) := by
  obtain ⟨A,w⟩ := h.labels
  have z := V.laws.infinity.1.1
  have f := lift_map ι w
  have g := lift_map ι h.widths
  rw [ι.natural] at f g
  refine ⟨⟨_,f⟩,g,?_,?_,?_,?_,?_⟩
  · intro i p
    obtain ⟨a,j,rfl⟩ := actual_inclusion_nat ι p
    rw [lift_app ι w j,lift_app ι lm j]
    exact (ι.mem _ _).mpr (h.localLabel _ j)
  · intro i j p q o x y
    obtain ⟨a,l,rfl⟩ := actual_inclusion_nat ι p
    obtain ⟨b,k,rfl⟩ := actual_inclusion_nat ι q
    obtain ⟨t,u,e,r,m,n⟩ := h.fall _ _ l k ((ι.graph _ _ _).mp o)
      (mt (ι.mem _ _).mpr x) (mt (ι.mem _ _).mpr y)
    rw [lift_app ι w l,lift_app ι w k,lift_app ι lm k,←ι.ordered]
    exact ⟨_,_,(ι.graph _ _ _).mpr e,(ι.graph _ _ _).mpr r,(ι.mem _ _).mpr m,(ι.mem _ _).mpr n⟩
  · intro i p x
    obtain ⟨a,l,rfl⟩ := actual_inclusion_nat ι p
    obtain ⟨u,t,m⟩ := h.level _ l ((ι.mem _ _).mp x)
    rw [lift_app ι w l,lift_app ι h.widths l,s _ (h.widths.2 _ l).1]
    exact ⟨_,t.image ι lm z l,(ι.mem _ _).mpr m⟩
  · intro i j p q o x
    obtain ⟨a,l,rfl⟩ := actual_inclusion_nat ι p
    obtain ⟨b,k,rfl⟩ := actual_inclusion_nat ι q
    obtain ⟨t,u⟩ := h.above _ _ l k ((ι.graph _ _ _).mp o) ((ι.mem _ _).mp x)
    rw [lift_app ι h.widths l,lift_app ι h.widths k]
    exact ⟨(ι.mem _ _).mpr t,(ι.mem _ _).mpr u⟩
  intro i j p q o x
  obtain ⟨a,l,rfl⟩ := actual_inclusion_nat ι p
  obtain ⟨b,k,rfl⟩ := actual_inclusion_nat ι q
  obtain ⟨v,u,t,c,e,r,m,n,j₀,d₀,d₁,d₂⟩ := h.advance _ _ l k ((ι.graph _ _ _).mp o)
    ((ι.mem _ _).mp x)
  rw [lift_app ι w l,lift_app ι w k,lift_app ι lm k,←ι.ordered]
  exact ⟨_,_,_,_,(ι.graph _ _ _).mpr e,(ι.graph _ _ _).mpr r,
    (ι.mem _ _).mpr m,(ι.mem _ _).mpr n,j₀.image ι lm z k,
    (ι.mem _ _).mpr d₀,(ι.mem _ _).mpr d₁,(ι.mem _ _).mpr d₂⟩


end IU13B2.Dyadic.InternalTree.Loom
