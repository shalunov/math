import RelayConesClosure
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

open IU11121.Hull

theorem algebra_true (V : ZFCModel.{0}) (s : Nat → V.obj) :
    algebraSentence.holds V.mem s := by
  apply (holds_both V.toSets _ _ _).mpr
  refine ⟨?_,(holds_both V.toSets _ _ _).mpr ⟨?_,?_⟩⟩
  · intro x y
    apply (holds_ex V.toSets _ _).mpr
    exact ⟨V.pair x y,(holds_pair V.toSets _ V.laws _ _ _).mpr rfl⟩
  · intro x
    apply (holds_ex V.toSets _ _).mpr
    refine ⟨V.sUnion x,?_⟩
    intro z
    rw [holds_iff V.toSets,holds_ex V.toSets]
    simp only [holds_both V.toSets]
    exact V.laws.union_spec x z
  intro x y
  obtain ⟨t,p⟩ := V.cartesian x y
  apply (holds_ex V.toSets _ _).mpr
  refine ⟨t,?_⟩
  intro z
  rw [holds_iff V.toSets]
  simp only [holds_ex V.toSets,holds_both V.toSets,holds_ordered V.toSets _ V.laws]
  exact p z

theorem cut_true (V : ZFCModel.{0}) (φ : Formula) (s : Nat → V.obj) :
    (cutSentence φ).holds V.mem s := by
  let t := fun i => s (i+1)
  obtain ⟨B,b⟩ := V.laws.separation φ t (s 0)
  apply (holds_ex V.toSets _ _).mpr
  refine ⟨B,?_⟩
  intro z
  rw [holds_iff V.toSets,holds_both V.toSets,renamed]
  have e : push z (push B s) ∘ push 0 (fun i => i+3) = push z t := by
    funext i; cases i <;> rfl
  rw [e]
  exact b z

def acceptedLaws (l : List Formula) :=
  ∀ (V : ZFCModel.{0}) (s : Nat → V.obj), ∀ θ ∈ l, θ.holds V.mem s

theorem acceptedLaws.at_reader (h : acceptedLaws l) (M : Presentation O)
    (r : GraphReader V) (π z : V.obj) : testsAt M r π z l :=
  fun _ _ _ _ => h V _

end IU13B2.Dyadic.InternalTree.Loom
