import B2OriginalCollision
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

/-- If a sign has no ground table, every realization of its two
    auxiliary arenas has an unanswered request or actually generates
    opposed avoidance strategies meeting at a fresh gap. -/
def obstructedSign (V : ZFCModel.{0}) {δ : V.obj} (a : actualAlphabet V δ) (R : V.obj) :=
  originalSign V R ∧ noTable V R ∧
    ∀ tasks γ T U, playOnTrees V a tasks R γ T U →
      (∃ q ∈ tasks, ∀ σ, V.Map σ V.omega q.attempts →
        ∃ n, V.mem n V.omega ∧ ¬V.atPair q.edges (V.app σ (V.succ n)) (V.app σ n)) ∨
      collision (checkInclusion (levyPresentation V δ) a.gen) γ T U

theorem noTable.obstruction (h : noTable V R) (r : originalSign V R) (a' : actualAlphabet V δ) :
    obstructedSign V a' R := by
  refine ⟨r,h,?_⟩
  intro tasks γ T U p
  by_cases c : collision (checkInclusion (levyPresentation V δ) a'.gen) γ T U
  · exact .inr c
  left
  by_contra u
  have b : branchAnswers V tasks := by
    intro q l
    by_contra j
    apply u
    refine ⟨q,l,?_⟩
    intro σ m
    by_contra k
    apply j
    exact ⟨σ,m,fun n i => Classical.byContradiction (fun w => k ⟨n,i,w⟩)⟩
  exact c ((p.win_or_collision b).resolve_left h.failure)

theorem final_obstruction {δ' : (extension M g).obj}
    (a' : actualAlphabet (extension M g) δ') (t : ¬finalDecisions M g) :
    ∃ R, obstructedSign (extension M g) a' R := by
  by_contra e
  apply t
  apply original_decisions
  intro R s
  exact Classical.byContradiction (fun b => e ⟨R,(s.signed.1.no_table b).obstruction s a'⟩)

end IU13B2.Dyadic.InternalTree.Loom
