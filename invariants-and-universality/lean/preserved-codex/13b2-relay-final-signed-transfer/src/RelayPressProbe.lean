import RelayPressGrid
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

theorem probeAxioms (e : Inclusion V E) (π r D P L : V.obj)
    (s : Fin 24 → V.obj) (f : Formula) :
    diagramSat E (e.j π) (e.j r) (e.j D)
      (requestSlots E (e.j P) (e.j L) (readWindow (e.j ∘ s))) f ↔
    diagramSat V π r D (requestSlots V P L (readWindow s)) f := by
  have k : requestSlots E (e.j P) (e.j L) (readWindow (e.j ∘ s)) =
      e.j ∘ requestSlots V P L (readWindow s) := by
    funext n
    rcases n with _|(_|n)
    · rfl
    · rfl
    change readWindow (e.j ∘ s) n = e.j (readWindow s n)
    unfold readWindow
    split <;> rfl
  rw [k]
  exact diagram_absolute e _ _ _ _ _

theorem oldProbe (e : Inclusion V E) (l : List Formula) (π z x y : V.obj) (β : Prop)
    (r D P L B c H i : V.obj) (s : Fin 24 → V.obj) :
    realProbe E l (e.j π) (e.j z) (e.j x) (e.j y) β
      (e.j r) (e.j D) (e.j P) (e.j L) (e.j B) (e.j c) (e.j H) (e.j i) (e.j ∘ s) ↔
    realProbe V l π z x y β r D P L B c H i s := by
  have a := oldForcingDiagram e π r D P L B c
  have b := oldAllNumbers e π r H
  have h := oldNamesSubset e π r H i V.omega
  have k := probeAxioms e π r V.omega B i s (probe_formula β).choose
  rw [e.natural] at h k
  constructor
  · intro m
    exact ⟨a.mp m.diagram,b.mp m.chart,(e.mem _ _).mp m.omega,h.mp m.natural,
      fun j => (e.mem _ _).mp (m.enters j),(oldNamesSubset e _ _ _ _ _).mp m.zed,
      (oldNamesSubset e _ _ _ _ _).mp m.input,(oldNamesSubset e _ _ _ _ _).mp m.output,
      fun q u => (probeAxioms e _ _ _ _ _ _ q).mp (m.axioms q u),k.mp m.accepts⟩
  intro m
  exact ⟨a.mpr m.diagram,b.mpr m.chart,(e.mem _ _).mpr m.omega,h.mpr m.natural,
    fun j => (e.mem _ _).mpr (m.enters j),(oldNamesSubset e _ _ _ _ _).mpr m.zed,
    (oldNamesSubset e _ _ _ _ _).mpr m.input,(oldNamesSubset e _ _ _ _ _).mpr m.output,
    fun q u => (probeAxioms e _ _ _ _ _ _ q).mpr (m.axioms q u),k.mpr m.accepts⟩

end IU13B2.Dyadic.InternalTree.Loom
