import RelayHonestMaster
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

theorem needsTrace (V : ZFCModel.{0}) :
    Needs V (fun A => ∀ P L, V.mem P A → V.mem L A → Reading.Tests V P L A) := by
  have w := needsFour (V := V) (fun P L p q D => Reading.Fork V P L p q D)
    (by unfold Reading.Fork; int16410)
  apply w.gives
  intro A k P L i j p q u v
  apply k _ _ _ _ i j u v
  exact V.cut P (push L (push p (push q (V.env P)))) (fun s =>
    V.atPair (s 1) (s 0) (s 2) ∧ V.atPair (s 1) (s 0) (s 3) ∨
      ¬∃ t, V.mem t (s 4) ∧ V.atPair (s 1) t (s 0) ∧ V.atPair (s 1) t (s 2) ∧ V.atPair (s 1) t (s 3))
    (by int16410)

def deliversBit (V : ZFCModel.{0}) (P L B a n w p q : V.obj) :=
  V.mem p P ∧ V.mem q P ∧ V.atPair L w p ∧ V.atPair L w q ∧ Wire V B a n p q

def decidesBit (V : ZFCModel.{0}) (P L B a n D : V.obj) :=
  ∀ w, V.mem w D ↔ V.mem w P ∧
    ((∃ p q, deliversBit V P L B a n w p q) ∨
      ¬∃ v, V.mem v P ∧ V.atPair L v w ∧ ∃ p q, deliversBit V P L B a n v p q)

theorem exists_decides (V : ZFCModel.{0}) (P L B a n : V.obj) :
    ∃ D, decidesBit V P L B a n D := by
  exact V.cut P (push P (push L (push B (push a (V.env n))))) (fun s =>
    (∃ p q, deliversBit V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0) p q) ∨
    ¬∃ v, V.mem v (s 1) ∧ V.atPair (s 2) v (s 0) ∧
      ∃ p q, deliversBit V (s 1) (s 2) (s 3) (s 4) (s 5) v p q)
    (by unfold deliversBit Wire; int16410)

theorem decidesBit.dense (h : decidesBit V P L B a n D) (o : OrderOn V P L) :
    DenseOn V P L D := by
  refine ⟨fun _ m => ((h _).mp m).1,?_⟩
  intro w i
  by_cases b : ∃ v, V.mem v P ∧ V.atPair L v w ∧ ∃ p q, deliversBit V P L B a n v p q
  · obtain ⟨v,m,j,d⟩ := b
    exact ⟨v,(h v).mpr ⟨m,.inl d⟩,j⟩
  exact ⟨w,(h w).mpr ⟨i,.inr b⟩,o.refl _ i⟩

end IU13B2.Dyadic.InternalTree.Loom
