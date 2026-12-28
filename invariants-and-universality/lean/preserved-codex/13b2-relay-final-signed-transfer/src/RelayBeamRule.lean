import RelayBeamOld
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


def readPoints (V : ZFCModel.{0}) (W o z i A C R Z k F H B g : V.obj) :=
  ∀ p, V.mem p C → ∀ v, V.mem v H → ∀ y, V.mem y B → V.atPair g v y →
    Fiber V i C (SetOf V F) p v →
      validAll V W o z y ∧
      (∀ n, V.mem n o → (MarkStem V k y n ↔ shines V A C R Z i n p (SetOf V F))) ∧
      ∀ q, V.mem q C → ∀ u, V.mem u H → ∀ t, V.mem t B →
        V.atPair g u t → Fiber V i C (SetOf V F) q u →
          compatibleHere V W o z y t → Bank13B2.common V C R p q

def readSheets (V : ZFCModel.{0}) (W o z i C R H B g : V.obj) :=
  (∀ D, V.mem D H → DenseOn V C R D →
    ∃ N, V.mem N H ∧ drawnSheet V H i C D N ∧ ∃ y, V.mem y B ∧ V.atPair g N y ∧
      denseHere V W o z y) ∧
  ∃ N, V.mem N H ∧ drawnSheet V H i C C N ∧ ∃ y, V.mem y B ∧ V.atPair g N y ∧
    coverHere V W o z y

def readBench (V : ZFCModel.{0}) (W o z i A C R Z k F H : V.obj) :=
  ∃ B, V.mem B W ∧ ∃ g, V.mem g W ∧ readRule V H F B g ∧
    readPoints V W o z i A C R Z k F H B g ∧ readSheets V W o z i C R H B g

theorem in_transitive_fiber (h : V.isTrans H) (w : V.mem Y H)
    (z : Fiber V i Y G p u) : V.mem u H :=
  (Fragment.components h (h _ (h _ w _ z.1) _ z.2.1)).2

theorem image_transitive (e : Inclusion V E) (a : V.isTrans H) : E.isTrans (e.j H) := by
  intro x j y k
  obtain ⟨u,m,rfl⟩ := (e.members _ _).mp j
  obtain ⟨v,n,rfl⟩ := (e.members _ _).mp k
  exact (e.mem _ _).mpr (a _ m _ n)

end IU13B2.Dyadic.InternalTree.Loom
