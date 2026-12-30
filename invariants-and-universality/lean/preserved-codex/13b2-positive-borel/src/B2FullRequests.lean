import B2OriginalRanks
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

variable {q : copyRequest V}

def playedRequests (V : ZFCModel.{0}) : Set (copyRequest V) :=
  {p | ∃ f, copyGameBranch V p.attempts p.edges f}

theorem played_answers (V : ZFCModel.{0}) : branchAnswers V (playedRequests V) :=
  fun _ h => h

theorem properDiagram.full (d : properDiagram q) (n : ¬gameRank q) :
    ∃ p ∈ playedRequests V, p.order = q.order ∧ p.arrows = q.arrows ∧
      p.stages = q.stages ∧ p.root = q.root ∧ p.target = q.target ∧
      p.enumeration = q.enumeration ∧ V.sub q.attempts p.attempts ∧
      (∀ X, V.mem X p.attempts ↔
        ActualAttemptNode V V.omega V.empty p.order p.enumeration p.arrows p.root p.target X) ∧
      (∀ X Y, V.atPair p.edges X Y ↔
        V.mem X p.attempts ∧ V.mem Y p.attempts ∧ ActualAttemptExtends V X Y) := by
  obtain ⟨_,u⟩ := q.valid.stages
  obtain ⟨_,_,_,_,_,R,μ,S,w,_,_,_,_,_,_,_,_,a,b,_⟩ := (d.copy u).mpr n
  obtain ⟨_,_,_,_,_,_,_,sm,r,k,z⟩ := w
  let l : copyGameDiagram V q.order q.enumeration q.arrows q.stages q.root q.target R μ :=
    { q.valid with nodes := k, order := z }
  let p : copyRequest V := { q with attempts := R, edges := μ, valid := l }
  exact ⟨p,⟨S,sm,r⟩,rfl,rfl,rfl,rfl,rfl,rfl,fun _ h => (a _).mpr (q.valid.nodes _ h),a,b⟩

theorem copiedSection.normalize {tasks : Set (copyRequest V)} (h : copiedSection V tasks γ T)
    (d : ∀ q ∈ tasks, properDiagram q) (n : ∀ q ∈ tasks, ¬gameRank q) :
    copiedSection V (playedRequests V) γ T := by
  obtain ⟨l,q,m,R,X,W,e,Z,v,t⟩ := h
  obtain ⟨p,u,i,j,k,r,_⟩ := (d q m).full (n q m)
  refine ⟨l,p,u,R,X,W,e,Z,v,?_⟩
  rw [i,j,k,r]
  exact t

end IU13B2.Dyadic.InternalTree.Loom
