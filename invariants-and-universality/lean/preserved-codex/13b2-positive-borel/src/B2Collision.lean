import B2FreshGap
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

/-- The actual counterplay, on the same alphabet and in the same collapse.
    Both players must avoid the corresponding section on *every* input. -/
def collision (ι : Inclusion V N₀) (γ T U : V.obj) :=
  ∃ f g x y, LeadCausal N₀ f ∧ ReplyCausal N₀ g ∧
    (∀ v, N₀.mem v (C N₀) → ¬ordinalProjection N₀ (ι.j γ) (ι.j U) (N₀.app f v) v) ∧
    (∀ u, N₀.mem u (C N₀) → ¬ordinalProjection N₀ (ι.j γ) (ι.j T) u (N₀.app g u)) ∧
    N₀.app f y = x ∧ N₀.app g x = y ∧ freshGap ι γ T U x y

theorem pairedArenas.win_or_collision {tasks : Set (copyRequest V)}
    {D' F' d' : N₀.obj}
    (h : pairedArenas V N₀ tasks d γ T U D' F' d' (ι.j γ) (ι.j T) (ι.j U))
    (s : signedTrees V R γ T U) (b : branchAnswers V tasks) (m : moveAlphabet N₀ D' F')
    (q : dropped V d) (q' : dropped N₀ d') : won V R ∨ collision ι γ T U := by
  rcases arenaData.positive (R := R) (t₁ := sectionLevels V T)
      (u₁ := sectionLevels N₀ (ι.j T)) h.1 b m q q'
      (fun _ _ i j w => (s.positive _ _ i j).mp (sectionLevels.passes.mp w))
      with v|⟨g,c,t⟩
  · exact .inl (.inl v)
  rcases h.2.negative (R := R) b m
      (fun _ _ i j w => (s.negative _ _ i j).mp (sectionLevels.passes.mp w))
      with v|⟨f,e,u⟩
  · exact .inl (.inr v)
  obtain ⟨x,y,i,j,r,l⟩ := internal_strategies_meet e c
  have pos z k := fun w => t z k (sectionLevels.passes.mpr w)
  have neg z k := fun w => u z k (sectionLevels.passes.mpr w)
  exact .inr ⟨f,g,x,y,e,c,neg,pos,r,l,s.gap ι i j (l ▸ pos x i) (r ▸ neg y j)⟩

end IU13B2.Dyadic.InternalTree.Loom
