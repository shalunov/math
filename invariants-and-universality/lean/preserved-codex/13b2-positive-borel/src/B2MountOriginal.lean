import B2ForcedSections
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

theorem game_atomic (h : Elementary V X Y f) : AttemptAtomic V f X Y := by
  refine ⟨LevyGraph.of_map h.1,?_⟩
  intro x y u v p q
  rw [← map_at h.1 p,← map_at h.1 q]
  have m := (pair_domain h.1 p).1
  have n := (pair_domain h.1 q).1
  exact ⟨⟨fun e => congrArg (V.app f) e,h.2.1 _ _ m n⟩,(h.mem_iff m n).symm⟩

theorem mounted_play (orig : OriginalTreeDiagram V L I J F)
    (h : SameModelCopiedBranch V L I J E π Q U) :
    ∃ P G L' J' B X k, copyGameRun V I J L π Q P G ∧
      V.app G V.empty = π ∧ V.Map L' V.omega U ∧
      (∀ i, V.mem i V.omega → V.app L' i = V.app L (V.app P i)) ∧
      ActualLimitMount V L' J' X B G ∧ Elementary V X Q k ∧
      (∀ y, V.mem y X → V.app k y = y) ∧
      (∀ a, V.mem a (V.app L V.empty) → V.atPair π a (V.app k (V.app (V.app G V.empty) a))) := by
  obtain ⟨P,G,B,L',J',_,_,_,X,k,w,r,_,m,l,_,_,_,_,_,mt,ek,fix,base⟩ :=
    actual_mounted_copied_branch h
  obtain ⟨pm,z,t,b,e,_,sq,_⟩ := w
  rw [l _ V.laws.infinity.1.1,z] at base
  refine ⟨P,G,L',J',B,X,k,⟨pm,z,t,⟨B,b⟩,fun _ i => game_atomic (e _ i),
    actual_copy_all_squares orig pm t b e sq,?_⟩,r,m,l,mt,ek,fix,base⟩
  rw [r]
  exact fun _ u => u

end IU13B2.Dyadic.InternalTree.Loom
