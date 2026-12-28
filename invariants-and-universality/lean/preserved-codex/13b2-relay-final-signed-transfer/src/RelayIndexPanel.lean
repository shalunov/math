import RelayIndexPoint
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

def mountedPanel (V : ZFCModel.{0}) (φ : Formula) (l checks : List Formula) (S J P L : V.obj)
    (r₀ : Nat → V.obj) (π z x y : V.obj) (β : Prop) :=
  ∃ U Y Q R B q, ∃ s : Fin 24 → V.obj,
    Count V Y ∧ finiteProbe V (decidingLaws l) z x y β U Y Q R B (readWindow s) ∧
    s 4 = π ∧ V.mem q B ∧ everyReading V U Q R q V.omega s φ ∧
    V.sub S U ∧ agreesOn V checks S U P L Q R r₀ (readWindow s) ∧
    readyFor V U shelfLaws ∧ deckVotes V U J Q R π (s 21) (s 22)

def mountedDigits (V : ZFCModel.{0}) (φ : Formula) (l checks : List Formula) (a : Plate V)
    (n π z x y : V.obj) (β : Prop) :=
  ∃ r D P L B c H i q, ∃ s : Fin 24 → V.obj,
    realProbe V (decidingLaws l) π z x y β r D P L B c H i s ∧ gridMatch V π r H (s 4) ∧
    V.mem q D ∧ Bit V π r q B ∧ digitDecision V π r D P L q i s φ ∧
    matchesPanel V checks π a r D P L s ∧ shelfDigits V π r D i shelfLaws ∧
    ∃ j, linkedLength V π a n r D j ∧ deckDigits V π r D i (s 0) j P L (s 4) (s 21) (s 22)

theorem agreesOn.blank {s : Fin 24 → V.obj} {r : GraphReader V}
    (a : agreesOn V pulseQueries S U P L Q R (refArgs V r π z) (readWindow s))
    (w : alphabet V J S) : s 0 = V.empty := by
  have b := a.reduce (l := machineQueries) (fun _ m => List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))))))
  exact (b.small w.omega w.transitive).1

end IU13B2.Dyadic.InternalTree.Loom
