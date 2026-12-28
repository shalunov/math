import RelayPressStage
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

open IU13B1.Reflection

def projectiveAlternative (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G) :=
  let E := extension M g
  let v := checkInclusion M g
  ∃ R Y D, ActualRows sys M g R Y D ∧
    ∀ A, ContinuousTests E A → vertical E A → ∀ C₀, Bank13B2.Club V C₀ →
      ∃ π F, Grid V π ∧ sectionList E (v.j π) A F ∧
        ∃ B, Bank13B2.Club V B ∧ V.sub B C₀ ∧
          (∀ a, V.mem a B → V.Cofinality V.omegaOne a → numericStage sys M g A F a π) ∧
          ∀ l, fixedSigns E A l ∨
            ∃ S, Stationary E S ∧ ∀ i, E.mem i S → rowDenial E A D (v.j π) i l ∧
              ∃ a, V.mem a B ∧ V.Cofinality V.omegaOne a ∧ v.j a = i ∧
                obstructionStage sys M g A F a π l

theorem projective_alternative (sys : System V P L T D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (q : numericReflection sys M g) : projectiveAlternative sys M g := by
  obtain ⟨R,Y,D,t⟩ := actual_rows sys M g
  refine ⟨R,Y,D,t,?_⟩
  intro A h w C₀ b
  obtain ⟨π,F,d,u,B,p,c,_,y⟩ := q A h w C₀ b
  refine ⟨π,F,d,u,B,p,c,y,?_⟩
  intro l
  by_cases m : fixedSigns (extension M g) A l
  · exact .inl m
  obtain ⟨S,j,o⟩ := t.obstruction hc d p m
  right
  refine ⟨_,j,?_⟩
  intro i v
  obtain ⟨r,a,k,cf,rfl⟩ := o i v
  exact ⟨r,a,k,cf,rfl,t.split hc d (p.sub _ k) r (y a k cf)⟩

end IU13B2.Dyadic.InternalTree.Loom
