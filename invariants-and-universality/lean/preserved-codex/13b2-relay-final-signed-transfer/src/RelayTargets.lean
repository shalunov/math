import RelayActualReindexed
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

def targetList (V : ZFCModel.{0}) (A R L p B : V.obj) :=
  ∀ D, V.mem D B ↔ (V.mem D A ∧ DenseOn V R L D) ∨
    (∀ x, V.mem x D ↔ V.mem x R ∧ V.atPair L x p)

theorem targets_exist (V : ZFCModel.{0}) (A R L p : V.obj) :
    ∃ B, targetList V A R L p B := by
  obtain ⟨B,b⟩ := V.cut (V.power R) (push A (push R (push L (V.env p))))
    (fun s => (V.mem (s 0) (s 1) ∧ DenseOn V (s 2) (s 3) (s 0)) ∨
      (∀ x, V.mem x (s 0) ↔ V.mem x (s 2) ∧ V.atPair (s 3) x (s 4)))
    (by unfold DenseOn; int16410)
  refine ⟨B,fun D => (b _).trans (and_iff_right_of_imp ?_)⟩
  intro m
  apply (V.laws.power_spec _ _).mpr
  rcases m with k|k
  · exact k.2.1
  exact fun _ i => ((k _).mp i).1

def carrierTest (V : ZFCModel.{0}) (K N D z : V.obj) :=
  ∀ u, V.atPair K u z → ∃ w, V.atPair K w u ∧
    ∃ p v, V.mem p D ∧ V.atPair N p v ∧ V.atPair K w v

def coherenceTest (V : ZFCModel.{0}) (K N R L z : V.obj) :=
  ∀ u, V.atPair K u z → ∀ p q v w, V.atPair N p v → V.atPair N q w →
    V.atPair K u v → V.atPair K u w → Bank13B2.common V R L p q

def liftTest (V : ZFCModel.{0}) (K N B R L z : V.obj) :=
  V.atPair K z z ∧ (∀ D, V.mem D B → carrierTest V K N D z) ∧ coherenceTest V K N R L z

theorem carrier_test_fo (K N D z : Nat) :
    Uniform (fun V s => carrierTest V (s K) (s N) (s D) (s z)) := by
  unfold carrierTest
  packetFO

theorem coherent_fo (K N R L z : Nat) :
    Uniform (fun V s => coherenceTest V (s K) (s N) (s R) (s L) (s z)) := by
  unfold coherenceTest Bank13B2.common
  packetFO

theorem lift_test_fo (K N B R L z : Nat) :
    Uniform (fun V s => liftTest V (s K) (s N) (s B) (s R) (s L) (s z)) := by
  unfold liftTest
  exact con (SyntaxAll.entryF K z z) (con (allF (toF (memF 0 (B+1))
    (carrier_test_fo (K+1) (N+1) 0 (z+1)))) (coherent_fo K N R L z))

end IU13B2.Dyadic.InternalTree.Loom
