import B2SameIssuer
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

variable {tasks : Set (copyRequest V)} {h k₀ : V.obj → V.obj → V.obj}

def rejectedPlay (ι : Inclusion V N₀) (tasks : Set (copyRequest V)) (γ T : V.obj)
    (h k : V.obj → V.obj → V.obj) :=
  ∃ X a D₀ D₁ B x y U, playMachine V X a D₀ D₁ ∧ V.mem x (C V) ∧ V.mem y (C V) ∧
    gamePath V X a D₀ D₁ x U ∧ playRead V true U B y ∧
    ¬treePass V γ (sectionLevels V T (h x y) (k x y)) ∧
    levelTree V γ (sectionLevels V T (h x y) (k x y)) ∧
    ∃ q ∈ tasks, gameRank q ∧
      CopyPositionRank N₀ (ι.j q.stages) (ι.j q.order) (ι.j q.arrows) (ι.j q.root) (ι.j q.target) ∧
      ∃ R Y W e Z, nodeEdges V Z R ∧ stagePattern V q.order q.arrows q.stages q.root
        (sectionLevels V T (h x y) (k x y)) R Y W e ∧
      ∀ D, V.mem V.empty D → V.sub D V.omega → missingIssuer ι q R Y W e D

theorem originalBlock.rejected (v : originalBlock ι tasks γ T h k₀) :
    rejectedPlay ι tasks γ T h k₀ := by
  obtain ⟨X,a,D₀,D₁,B,x,y,U,f,u,w,l,b,n,t,q,m,k,o,R,Y,W,e,Z,p,g,h'⟩ := v
  exact ⟨X,a,D₀,D₁,B,x,y,U,f,u,w,l,b,n,t,q,m,k,o,R,Y,W,e,Z,p,g,
    fun A i j => (h' A i j).missing (task := q) j⟩

theorem blockedGames.rejected (v : blockedGames ι tasks b ξ P Q) :
    rejectedPlay ι tasks ξ P (fun _ y => y) (fun x _ => V.app b x) ∨
    rejectedPlay ι tasks ξ Q (fun x _ => x) (fun _ y => y) :=
  Or.imp originalBlock.rejected originalBlock.rejected v


end IU13B2.Dyadic.InternalTree.Loom
