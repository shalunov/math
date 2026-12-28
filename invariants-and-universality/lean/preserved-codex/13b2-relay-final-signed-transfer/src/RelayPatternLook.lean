import RelayPatternAlphabet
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

def entryLine {α : Type} (u : Fin 5 → α) (P L : α) (s : Nat → α) :=
  push (u 0) (push (u 1) (push (u 2) (push (u 3) (push (u 4)
    (push P (push L (putTest s (s 0) (s 0))))))))

theorem entryLine.map {α γ : Type} (u : Fin 5 → α) (P L : α) (s : Nat → α) (f : α → γ) :
    f ∘ entryLine u P L s = entryLine (f ∘ u) (f P) (f L) (f ∘ s) := by
  funext n
  rcases n with _|(_|(_|(_|(_|(_|(_|j)))))) <;> try rfl
  change f (putTest s (s 0) (s 0) j) = putTest (f ∘ s) (f (s 0)) (f (s 0)) j
  unfold putTest
  split <;> rfl

theorem entryLine.valid {A : Type} {u : Fin 5 → A} {P L : A} {s : Nat → A} {J : A → Prop}
    (m : ∀ i, J (u i)) (p : J P) (l : J L) (w : ∀ n, J (s n)) :
    ∀ i, J (entryLine u P L s i) := by
  rintro (_|(_|(_|(_|(_|(_|(_|j)))))))
  · exact m 0
  · exact m 1
  · exact m 2
  · exact m 3
  · exact m 4
  · exact p
  · exact l
  change J (putTest s (s 0) (s 0) j)
  unfold putTest
  split <;> apply w

theorem probe_clear (r : GraphReader V) (π z x y : V.obj) (u : Fin 5 → V.obj) (P L : V.obj) :
    entryLine u P L (probes V r π z x y) = entryLine u P L (readArgs V r π z) := by
  have e : putTest (probes V r π z x y) V.empty V.empty =
      putTest (readArgs V r π z) V.empty V.empty := by
    funext n
    unfold probes putTest
    split <;> first | rfl | (split <;> first | rfl | contradiction)
  unfold entryLine
  exact congrArg (fun t => push (u 0) (push (u 1) (push (u 2) (push (u 3)
    (push (u 4) (push P (push L t))))))) e

end IU13B2.Dyadic.InternalTree.Loom
