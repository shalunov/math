import RelayImageDirac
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

theorem kernelTests.continuous (h : kernelTests V A) : ContinuousTests V A := by
  intro f p B b
  obtain ⟨Y,y,q⟩ := h.graph (continuous_borel p)
  have e : B = Y := by
    apply V.laws.ext
    intro x
    rw [b]
    exact ⟨fun ⟨a,m⟩ => (q _ a).mpr m,fun i => ⟨y.1 _ i,(q _ (y.1 _ i)).mp i⟩⟩
  exact e.symm ▸ y

def kernelConclusion (V : ZFCModel.{0}) :=
  ∀ A, (∀ t, V.mem t A → ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ t = V.ordered x y) →
    vertical V A → kernelTests V A → planeBorel V A

def totalConclusion (V : ZFCModel.{0}) :=
  ∀ u, V.Map u (C V) (C V) → (∀ v, BorelMap V v → Event V (fun x => V.app u x = V.app v x)) →
    BorelMap V u

theorem binaryBT.kernels (h : binaryBT V) : kernelConclusion V :=
  fun A k v t => h A k v t.continuous

theorem both_consequences [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (hc : CH V) (t : DyadicAgreement (extension M g)) (b : deltaGames (extension M g)) :
    let E := extension M g
    closedBT E ∧ binaryBT E ∧ kernelConclusion E ∧ totalConclusion E := by
  intro E
  have c := comparisonGame.conclusion sys M g hc t b
  refine ⟨c,c.binary,c.binary.kernels,?_⟩
  intro u m p
  have y : coincidence E u := fun _ z => p _ (continuous_borel z)
  obtain ⟨a,q⟩ := y.traces m
  exact total_agreement t b m y (closedTests.project sys hc M g (closedTests.cantor q) a)

end IU13B2.Dyadic.InternalTree.Loom
