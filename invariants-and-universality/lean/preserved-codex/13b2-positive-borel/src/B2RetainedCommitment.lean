import B2HistoryFailure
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

def retainedLabels (V : ZFCModel.{0}) (I J L π R X W d i j f : V.obj) :=
  (¬V.mem i X → ¬V.mem j X →
    ∃ u, V.atPair f (V.app W i) u ∧ V.mem u (V.app L j) ∧ V.mem (V.app W j) u) ∧
  (V.mem i X → V.mem j X ∧ V.mem (V.app d i) (V.app d j) ∧
    ∃ u z h, V.atPair f (V.app W i) u ∧ V.mem u (V.app L j) ∧
      V.mem z (V.app L j) ∧ atStage V I J L π j h R ∧
      V.mem u z ∧ V.mem (V.app W j) z ∧ V.mem z h)

theorem stagePattern.arrow_labels (t : stagePattern V I J L π T R X W d)
    (orig : OriginalTreeDiagram V L I J F) (iw : V.mem i V.omega) (jw : V.mem j V.omega)
    (ij : V.atPair I i j) (ff : StageArrow V J i j f) :
    retainedLabels V I J L π R X W d i j f := by
  constructor
  · intro a b
    obtain ⟨g,u,v,r⟩ := t.fall _ _ iw jw ij a b
    obtain rfl := orig.unique i j f g ff ⟨_,rfl,v⟩
    exact ⟨u,r⟩
  intro a
  obtain ⟨b,c⟩ := t.above _ _ iw jw ij a
  obtain ⟨g,u,z,h,v,r⟩ := t.advance _ _ iw jw ij a
  obtain rfl := orig.unique i j f g ff ⟨_,rfl,v⟩
  exact ⟨b,c,u,z,h,r⟩

def retainedObstruction (ι : Inclusion V N₀) (L I J π Q R X W d B : V.obj) :=
  ∃ i c, V.mem i B ∧
    copySink N₀ (ι.j L) (ι.j I) (ι.j J) (ι.j π) (ι.j Q) (ι.j B) (ι.j i) c ∧
    ∀ j, V.mem j B → V.atPair I i j →
    ∃ f, StageArrow V J i j f ∧ (∀ g, StageArrow V J i j g → g = f) ∧
      Elementary V (V.app L i) (V.app L j) f ∧ retainedLabels V I J L π R X W d i j f ∧
      noSquare ι (V.app L i) (V.app L j) f (ι.j Q) c ∧
      ∀ a : issuedEdge V (V.app L i) (V.app L j) f,
        a.unread ι (ι.j Q) c ∧ historyBreak ι L I J B i j f (ι.j π) (ι.j Q) c a


end IU13B2.Dyadic.InternalTree.Loom
