import B2StageList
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

theorem stageList.mounted (s : stageList N₀ Y₀' (ι.j L))
    (orig : OriginalTreeDiagram V L I J F)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U) (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (root : Elementary N₀ (ι.j (V.app L V.empty)) Q₀ π₀)
    (start : V.mem V.empty B) (sub : V.sub B V.omega)
    (play : NominalOldPlay ι L I J B π₀ Q₀) :
    ∃ P G, copyGameRun N₀ (ι.j I) (ι.j J) (ι.j L) π₀ Q₀ P G ∧ N₀.app G N₀.empty = π₀ := by
  obtain ⟨_,m⟩ := s.graph
  have graph i y (w : N₀.atPair Y₀' i y) : N₀.mem i N₀.omega ∧ y = N₀.app Y₀' i := by
    obtain ⟨_,z,r⟩ := m.1 _ w
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := N₀) r
    exact ⟨z,rfl⟩
  have p := actual_aligned_receiving_branch ι orig fw tr lm bd root start sub play
    (fun i w => ⟨_,(m.2 i w).2,s.row i w⟩)
    (fun i _ _ a b => (graph i _ a).2.trans (graph i _ b).2.symm)
    (fun i y a => (graph i y a).1)
  obtain ⟨P,G,_,_,_,_,_,z,x,_⟩ := mounted_play (actual_inclusion_original_tree ι orig lm tr) p
  exact ⟨P,G,z,x⟩

theorem stagePattern.extension_list (s : stagePattern V I J L π T R X W d)
    (ι : Inclusion V N₀) (m : moveAlphabet N₀ (ι.j A) Y₀')
    (lm : V.Map L V.omega U) (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A) :
    ∃ E, stageList N₀ E (ι.j L) := by
  have l := lift_map ι lm
  rw [ι.natural] at l
  apply m.list l
  · intro i p
    obtain ⟨j,k,rfl⟩ := actual_inclusion_nat ι p
    rw [lift_app ι lm k]
    exact old_subset ι (bd _ k)
  intro i p
  obtain ⟨j,k,rfl⟩ := actual_inclusion_nat ι p
  rw [lift_app ι lm k]
  exact ⟨_,(ι.mem _ _).mpr (s.localLabel j k)⟩


end IU13B2.Dyadic.InternalTree.Loom
