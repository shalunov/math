import RelayPickOne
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


def childSlot (V : ZFCModel.{0}) (Ω P L T U B R Z S i j A C Y N K F t u : V.obj) :=
  Construction.Row V T i t u ∧ ∃ q, V.mem q Y ∧ Bank13B2.Prefix V q i t ∧ V.atPair q i u ∧
    grants V Ω P L U B R Z S j A C N K F q

theorem dGrant [Countable V.obj] (Ω P L U B R Z S j A C N K F q : Nat) :
    V.D (fun t => grants V (t Ω) (t P) (t L) (t U) (t B) (t R) (t Z) (t S)
      (t j) (t A) (t C) (t N) (t K) (t F) (t q)) :=
  dNecessary P L q (request_event V Ω U B R Z S j A C N K F)

theorem dChildSlot (V : ZFCModel.{0}) [Countable V.obj] (Ω P L T U B R Z S i j A C Y N K F t u : Nat) :
    V.D (fun s => childSlot V (s Ω) (s P) (s L) (s T) (s U) (s B) (s R) (s Z) (s S)
      (s i) (s j) (s A) (s C) (s Y) (s N) (s K) (s F) (s t) (s u)) := by
  unfold childSlot Construction.Row Bank13B2.Prefix
  apply D.both
  · obtain ⟨_,h⟩ := lineF T t i u
    exact ⟨_,h V⟩
  repeat first | apply dGrant | apply D.atPair | apply D.orderedEq | apply D.atom | apply D.both |
                 apply D.every | apply D.some | apply D.iff

theorem poolChoices (V : ZFCModel.{0}) [Countable V.obj] (Ω P L T U B R Z S i j A C X Y N K F : V.obj) :
    ∃ W, V.Rel X (Rise.Choices V T) W (childSlot V Ω P L T U B R Z S i j A C Y N K F) :=
  V.relate X (Rise.Choices V T) (push Ω (push P (push L (push T (push U (push B
    (push R (push Z (push S (push i (push j (push A (push C (push Y (push N (push K (V.env F)))))))))))))))))
    (fun s => childSlot V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9)
      (s 10) (s 11) (s 12) (s 13) (s 14) (s 15) (s 16) (s 17) (s 18) (s 0) (s 1))
    (dChildSlot V 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 0 1)

end IU13B2.Dyadic.InternalTree.Loom
