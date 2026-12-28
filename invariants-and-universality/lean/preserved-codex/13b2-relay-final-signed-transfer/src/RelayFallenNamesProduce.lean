import RelayFallenNamesBase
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

theorem forcingPair.create (a : forcingPair V U Y P L B) (e : Inclusion V E)
    (m : ∀ θ ∈ labelLaws, Sat V U r₀ θ) (i : V.mem (r₀ 0) U)
    {F : E.obj} (w : LocalFilter E (e.j P) (e.j L) (e.j U) (SetOf E F)) :
    ∃ X, forcingPair E (e.j U) X (e.j P) (e.j L) F := by
  have t := trans_image e a.ground
  have p := (e.mem _ _).mpr a.carrier
  have j : E.mem ((e.j ∘ r₀) 0) (e.j U) := (e.mem _ _).mpr i
  exact labelSupply.full t p ((e.mem _ _).mpr a.order) (carry_order e a.laws)
    (labelLaws.supply t p j (fun _ b => (carry_sat e _ _ _).mpr (m _ b))) w

def acceptedAll (V : ZFCModel.{0}) (φ : Formula) (U P L q i : V.obj) (s : Fin 24 → V.obj) :=
  ∀ {O : IU11121.Forcing.Order V.toSets}, ∀ M : Presentation O,
    ∀ {G : Set V.obj}, ∀ g : Generic O G,
    let e := checkInclusion M g
    let E := extension M g
    ∀ F, LocalFilter E (e.j P) (e.j L) (e.j U) (SetOf E F) → E.mem (e.j q) F →
      ∃ X, forcingPair E (e.j U) X (e.j P) (e.j L) F ∧
        Sat E X (push F (push (e.j i) (readWindow (e.j ∘ s)))) φ

theorem everyReading.accepted {s : Fin 24 → V.obj}
    (a : everyReading V U P L q i s φ) (h : forcingPair V U Y P L B) (m : Count V U)
    (q₀ : V.mem q B) (o : V.mem i U) (u : ∀ j, V.mem (s j) U)
    (b : ∀ θ ∈ labelLaws, Sat V U r₀ θ) (t : V.mem (r₀ 0) U) :
    acceptedAll V φ U P L q i s := by
  intro O M G g e E F w n
  obtain ⟨X,d⟩ := h.create e b t w
  exact ⟨X,d,a.rises h m q₀ o u M g _ _ d n⟩

end IU13B2.Dyadic.InternalTree.Loom
