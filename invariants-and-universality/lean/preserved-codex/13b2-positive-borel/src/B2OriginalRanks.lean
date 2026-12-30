import B2MountOriginal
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

structure properDiagram {V : ZFCModel.{0}} (q : copyRequest V) : Prop where
  trans : ∀ i j k, V.atPair q.order i j → V.atPair q.order j k → V.atPair q.order i k
  domain : ∀ i a, V.atPair q.enumeration i a → V.mem i V.omega
  root : Elementary V (V.app q.stages V.empty) q.target q.root

def gameRank {V : ZFCModel.{0}} (q : copyRequest V) :=
  CopyPositionRank V q.stages q.order q.arrows q.root q.target

variable {q : copyRequest V}

theorem properDiagram.copy (d : properDiagram q) (u : V.Map q.stages V.omega U) :
    SameModelCopiedBranch V q.stages q.order q.arrows q.enumeration q.root q.target U ↔
      ¬gameRank q := by
  obtain ⟨F,h⟩ := q.original
  obtain ⟨B,w⟩ := q.valid.region
  apply actual_same_model_copied_branch_iff_unranked h q.forward d.trans u _
    q.valid.unique d.domain w d.root
  intro i r
  obtain ⟨a,p,m,_⟩ := q.valid.enums _ r
  exact ⟨a,p,m⟩

theorem properDiagram.play (d : properDiagram q) (n : ¬gameRank q) :
    ∃ P G, copyGameRun V q.order q.arrows q.stages q.root q.target P G ∧
      V.app G V.empty = q.root := by
  obtain ⟨_,o⟩ := q.original
  obtain ⟨_,u⟩ := q.valid.stages
  obtain ⟨P,G,_,_,_,_,_,p,r,_⟩ := mounted_play o ((d.copy u).mpr n)
  exact ⟨P,G,p,r⟩

theorem properDiagram.reject (d : properDiagram q)
    (t : stagePattern V q.order q.arrows q.stages q.root T R X W e)
    (r : nodeEdges V Z R) (l : levelTree V γ T) (n : ¬treePass V γ T) :
    gameRank q := by
  by_contra h
  obtain ⟨_,_,p,_⟩ := d.play h
  exact n (t.projection p q.valid.original r l)

end IU13B2.Dyadic.InternalTree.Loom
