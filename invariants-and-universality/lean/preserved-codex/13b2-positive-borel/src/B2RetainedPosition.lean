import B2RetainedCommitment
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

theorem stagePattern.retained (t : stagePattern V I J L π T R X W d)
    (orig : OriginalTreeDiagram V L I J F)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U) (root : Elementary V (V.app L V.empty) Q π)
    (rank : CopyPositionRank N₀ (ι.j L) (ι.j I) (ι.j J) (ι.j π) (ι.j Q))
    (start : V.mem V.empty B) (sub : V.sub B V.omega) :
    retainedObstruction ι L I J π Q R X W d B := by
  have rt := actual_inclusion_elementary ι root
  obtain ⟨i,c,ib,p⟩ := rank.old_sink orig tr lm rt start
  refine ⟨i,c,ib,p,?_⟩
  intro j jb ij
  have u := sub _ ib
  have v := sub _ jb
  obtain ⟨f,ff⟩ := orig.arrow _ _ u v (.inr ij)
  have el := orig.admissible _ _ _ u v (.inr ij) ff
  obtain ⟨n,r⟩ := p.old_arrow orig tr lm u v jb ij ff
  refine ⟨f,ff,fun g h => orig.unique _ _ _ _ h ff,el,t.arrow_labels orig u v ij ff,n,?_⟩
  intro a
  have b := a.unread_of_block (orig.ranks _ u) (orig.ranks _ v) el.1 r
  exact ⟨b,a.breaks_history orig fw tr lm sub ib rt.1 p.1 b⟩

theorem stagePattern.levy_obstruction
    (t : stagePattern V I J L π (sectionLevels V T x y) R X W d)
    (orig : OriginalTreeDiagram V L I J F)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U) (a : actualAlphabet V δ)
    (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) (V.app a.H δ))
    (root : Elementary V (V.app L V.empty) Q π)
    (r : nodeEdges V Z R) (l : levelTree V γ (sectionLevels V T x y))
    (rx : V.mem x (C V)) (ry : V.mem y (C V)) (no : ¬treePass V γ (sectionLevels V T x y)) :
    let ι := checkInclusion (levyPresentation V δ) a.gen
    ∃ E, stageList (extension (levyPresentation V δ) a.gen) E (ι.j L) ∧
      ∀ B, V.mem V.empty B → V.sub B V.omega → retainedObstruction ι L I J π Q R X W d B := by
  intro e
  obtain ⟨E,en⟩ := t.extension_list e a.table lm bd
  have h := t.copy_rank (ι := e) orig fw tr lm bd root r l rx ry no en.book
  exact ⟨E,en,fun _ v w => t.retained orig fw tr lm root h v w⟩


end IU13B2.Dyadic.InternalTree.Loom
