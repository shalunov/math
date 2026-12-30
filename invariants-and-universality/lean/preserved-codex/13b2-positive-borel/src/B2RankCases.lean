import B2FinalJoint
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

variable {θ : SilverLanguage.Formula (Fin 2)}

def highInput (V : ZFCModel.{0}) :=
  ∃ δ κ, Woodin V δ ∧ V.mem δ κ ∧ Inaccessible V κ ∧
    (omegaOneGood V κ ∨ sizeKappaGood V κ)

/-- A particular missing marked witness, still accompanied by all
    the rank parameters and support embeddings in the larger model. -/
def rankIssue (V : ZFCModel.{0}) (θ : SilverLanguage.Formula (Fin 2)) :=
  ∃ δ κ, Woodin V δ ∧ ∃ a : Inaccessible V κ, ∃ b : V.mem δ κ,
    ∃ H, ∃ v : levels V κ H,
      let W := rankModel a v
      let d : W.obj := ⟨δ,v.ordinals a.1.1 (at_top _ _) _ b⟩
      Woodin W d ∧ rankParameters a v ∧
        ∃ x : W.obj, ∀ y : W.obj, ¬silverAt W θ x y

theorem high_input_cases (θ : SilverLanguage.Formula (Fin 2))
    (h : IU16410.Consistent highInput) :
    IU16410.Consistent (fun W => (∃ δ, Woodin W δ) ∧ silverHolds W (silverEvery θ)) ∨
      ∃ V, rankIssue V θ := by
  obtain ⟨V,δ,κ,a,b,w,H,v,t,r⟩ := upper_cut_inputs h
  by_cases l : silverHolds (rankModel a v) (silverEvery θ)
  · exact .inl ⟨_,⟨_,t⟩,l⟩
  refine .inr ⟨V,δ,κ,w,a,b,H,v,t,r,?_⟩
  by_contra n
  apply l
  refine (silver_every _ _).mpr (fun x => ?_)
  exact Classical.byContradiction fun z => n ⟨x,fun y m => z ⟨y,m⟩⟩

theorem high_signed_cases (θ : SilverLanguage.Formula (Fin 2))
    (s : IU16410.Consistent highInput) :
    IU16410.Consistent pairedResult ∨ (∃ V, rankIssue V θ) ∨
      ∃ V : ZFCModel.{0}, Countable V.obj ∧ ∃ δ, Woodin V δ ∧ signedCases V δ θ := by
  rcases high_input_cases θ s with h|h
  · exact (signed_reduction h).imp id Or.inr
  exact .inr (.inl h)

end IU13B2.Dyadic.InternalTree.Loom
