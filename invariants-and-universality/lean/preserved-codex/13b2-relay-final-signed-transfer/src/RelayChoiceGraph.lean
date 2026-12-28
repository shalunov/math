import RelayMasterTest
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def choicesFor (V : ZFCModel.{0}) (K T a : V.obj) (θ : Formula) (s : Nat → V.obj) (p i : V.obj) :=
  Construction.Row V T a p i ∧ Interpret V K (push i s) θ p

theorem choices_for_fo (θ : Formula) (K T a p i : Nat) (ι : Nat → Nat) :
    Uniform (fun V s => choicesFor V (s K) (s T) (s a) θ (fun k => s (ι k)) (s p) (s i)) := by
  unfold choicesFor
  apply con (lineF T p a i)
  apply SyntaxAll.change (interpretationF θ K p (fun | 0 => i | n+1 => ι n))
  intro V s
  have eq : (fun j => s ((fun | 0 => i | n+1 => ι n) j)) =
      push (s i) (fun n => s (ι n)) := by funext j; cases j <;> rfl
  rw [eq]

theorem choices_for_rel (V : ZFCModel.{0}) (Q K T a : V.obj) (θ : Formula) (s : Nat → V.obj) :
    ∃ N, V.Rel Q (Rise.Choices V T) N (choicesFor V K T a θ s) := by
  obtain ⟨_,w⟩ := choices_for_fo θ 5 6 7 0 1 (fun n => n+3+5)
  obtain ⟨N,k⟩ := V.relate Q (Rise.Choices V T) (push K (push T (push a s)))
    (fun u => choicesFor V (u 2) (u 3) (u 4) θ (fun n => u (n+5)) (u 0) (u 1))
    (by exact ⟨_,w V⟩)
  exact ⟨N,k⟩

end IU13B2.Dyadic.InternalTree.Loom
