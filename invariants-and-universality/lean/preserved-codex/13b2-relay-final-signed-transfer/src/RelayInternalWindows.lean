import RelayInternalReals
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

def readWindow {ι : Type} (s : Fin 24 → ι) (i : Nat) :=
  if h : i < 24 then s ⟨i,h⟩ else s 0

theorem window_valid {ι : Type} {s : Fin 24 → ι} {J : ι → Prop}
    (v : ∀ i, J (s i)) : ∀ i, J (readWindow s i) := by
  intro i
  unfold readWindow
  split <;> exact v _

theorem window_arguments (r : GraphReader V) (π z x y : V.obj) :
    readWindow (fun i => putTest (readArgs V r π z) x y i.val) = putTest (readArgs V r π z) x y := by
  funext i
  unfold readWindow
  split
  · rfl
  have j : putTest (readArgs V r π z) x y i = V.empty := by
    unfold putTest
    split <;> first | omega | unfold readArgs; split <;> first | rfl | omega
  rw [j]
  rfl

def requestSlots (V : ZFCModel.{0}) (P L : V.obj) (s : Nat → V.obj) := push P (push L s)

structure finiteProbe (V : ZFCModel.{0}) (l : List Formula) (z x y : V.obj) (β : Prop)
    (U Y P L B : V.obj) (s : Nat → V.obj) : Prop where
  pair : forcingPair V U Y P L B
  omega : V.mem V.omega U
  enters : ∀ i, V.mem (s i) U
  zed : s 5 = z
  input : s 6 = x
  output : s 7 = y
  axioms : ∀ q ∈ l, Sat V U (requestSlots V P L s) q
  accepts : Sat V Y (push B (push V.omega s)) (probe_formula β).choose

structure realProbe (V : ZFCModel.{0}) (l : List Formula) (π z x y : V.obj) (β : Prop)
    (r D P L B c H i : V.obj) (s : Fin 24 → V.obj) : Prop where
  diagram : forcingDiagram V π r D P L B c
  chart : allNumbers V π r H
  omega : V.mem i D
  natural : namesSubset V π r H i V.omega
  enters : ∀ j, V.mem (s j) D
  zed : namesSubset V π r H (s 5) z
  input : namesSubset V π r H (s 6) x
  output : namesSubset V π r H (s 7) y
  axioms : ∀ q ∈ l, diagramSat V π r D (requestSlots V P L (readWindow s)) q
  accepts : diagramSat V π r V.omega (push B (push i (readWindow s))) (probe_formula β).choose

end IU13B2.Dyadic.InternalTree.Loom
