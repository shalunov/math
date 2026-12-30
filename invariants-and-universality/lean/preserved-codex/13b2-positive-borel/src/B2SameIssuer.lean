import B2RetainedGames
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

theorem noSquare.no_old_edge (s : noSquare ι A T f Q₀ s₀)
    (ta : V.isTrans A) (tt : V.isTrans T) (m : V.Map f A T)
    (um : V.Map u V.omega A) (uo : V.Onto u V.omega A)
    (p : Elementary N₀ (ι.j A) Q₀ s₀) : ¬ NominalEdgeAt V A T f := by
  intro n
  obtain ⟨rfl,w⟩ := actual_aligned_stationary ta tt m n um uo
  exact s ⟨s₀,p,fun x l => by rw [w x l]⟩

def missingIssuer (ι : Inclusion V N₀) (q : copyRequest V) (R X W d B : V.obj) :=
  ∃ i c, V.mem i B ∧ copySink N₀ (ι.j q.stages) (ι.j q.order) (ι.j q.arrows) (ι.j q.root)
    (ι.j q.target) (ι.j B) (ι.j i) c ∧
    ∀ j, V.mem j B → V.atPair q.order i j →
    ∃ f, StageArrow V q.arrows i j f ∧ (∀ g, StageArrow V q.arrows i j g → g = f) ∧
      Elementary V (V.app q.stages i) (V.app q.stages j) f ∧
      retainedLabels V q.order q.arrows q.stages q.root R X W d i j f ∧
      noSquare ι (V.app q.stages i) (V.app q.stages j) f (ι.j q.target) c ∧
      ¬ NominalEdgeAt V (V.app q.stages i) (V.app q.stages j) f

theorem retainedObstruction.missing {task : copyRequest V}
    (a : retainedObstruction ι task.stages task.order task.arrows task.root task.target R X W d B)
    (sub : V.sub B V.omega) : missingIssuer ι task R X W d B := by
  obtain ⟨i,c,b,p,r⟩ := a
  obtain ⟨_,o⟩ := task.original
  obtain ⟨_,m⟩ := task.valid.stages
  have iw := sub _ b
  obtain ⟨_,_,u,v⟩ := task.valid.enums _ iw
  have el := p.1.2.2.1
  rw [lift_app ι m iw] at el
  refine ⟨_,_,b,p,?_⟩
  intro j w ij
  obtain ⟨f,t,z,k,l,n,_⟩ := r j w ij
  exact ⟨_,t,z,k,l,n,n.no_old_edge (o.ranks _ iw) (o.ranks _ (sub _ w)) k.1 u v el⟩


end IU13B2.Dyadic.InternalTree.Loom
