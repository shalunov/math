import B2BlockedArrow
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

def stageBook (V : ZFCModel.{0}) (L E : V.obj) :=
  (∀ i, V.mem i V.omega → ∃ t, V.atPair E i t ∧ V.Map t V.omega (V.app L i)) ∧
  (∀ i a b, V.atPair E i a → V.atPair E i b → a = b) ∧
  (∀ i a, V.atPair E i a → V.mem i V.omega)

theorem stageList.book (s : stageList V E L) : stageBook V L E := by
  obtain ⟨_,m⟩ := s.graph
  have eq i b (p : V.atPair E i b) : V.mem i V.omega ∧ b = V.app E i := by
    obtain ⟨_,j,h⟩ := m.1 _ p
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
    exact ⟨j,rfl⟩
  exact ⟨fun i u => ⟨_,(m.2 i u).2,s.row _ u⟩,
    fun i _ _ p q => (eq i _ p).2.trans (eq i _ q).2.symm,fun i b p => (eq i b p).1⟩

theorem stageBook.image (s : stageBook V L E) (ι : Inclusion V N₀)
    (lm : V.Map L V.omega U) : stageBook N₀ (ι.j L) (ι.j E) := by
  refine ⟨?_,?_,?_⟩
  · intro i v
    obtain ⟨a,z,rfl⟩ := actual_inclusion_nat ι v
    obtain ⟨f,l,p⟩ := s.1 _ z
    rw [lift_app ι lm z]
    exact ⟨_,(ι.graph _ _ _).mpr l,ι.natural ▸ lift_map ι p⟩
  · intro i a b h p
    obtain ⟨j,x,rfl,rfl,u⟩ := actual_inclusion_graph_entry ι h
    obtain ⟨k,y,r,rfl,v⟩ := actual_inclusion_graph_entry ι p
    obtain rfl := ι.inj _ _ r
    exact congrArg ι.j (s.2.1 _ _ _ u v)
  intro i a p
  obtain ⟨j,x,rfl,rfl,h⟩ := actual_inclusion_graph_entry ι p
  exact ι.natural ▸ (ι.mem _ _).mpr (s.2.2 _ _ h)

theorem stageBook.rejected (s : stageBook V L E)
    (orig : OriginalTreeDiagram V L I J F)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U) (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (root : Elementary V (V.app L V.empty) Q π)
    (t : stagePattern V I J L π T R X W d)
    (r : nodeEdges V Z R) (l : levelTree V γ T) (n : ¬treePass V γ T) :
    CopyPositionRank V L I J π Q := by
  by_contra h
  have u := (actual_same_model_copied_branch_iff_unranked orig fw tr lm
    s.1 s.2.1 s.2.2 bd root).mpr h
  obtain ⟨_,_,_,_,_,_,_,p,_⟩ := mounted_play orig u
  exact n (t.projection p root.1 r l)


end IU13B2.Dyadic.InternalTree.Loom
