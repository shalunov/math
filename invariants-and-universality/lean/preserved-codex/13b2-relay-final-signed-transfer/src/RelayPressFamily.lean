import RelayPressBelow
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

structure Appearing (V : ZFCModel.{0}) (Y R H F : V.obj) : Prop where
  graph : V.Map F V.omegaTwo (V.power (C V))
  law : ∀ a, V.mem a V.omegaTwo → ∀ x,
    V.mem x (V.app F a) ↔ Appeared V Y R H V.omega a x

theorem appearing_family (V : ZFCModel.{0}) (Y R H : V.obj) :
    ∃ F, Appearing V Y R H F := by
  obtain ⟨_,r⟩ := V.relate V.omegaTwo (V.power (C V)) (push Y (push R (push H (V.env V.omega))))
    (fun s => ∀ x, V.mem x (s 1) ↔ Appeared V (s 2) (s 3) (s 4) (s 5) (s 0) x)
    (by unfold Appeared; int16410)
  obtain ⟨F,m,d⟩ := select r (by
    intro a i
    obtain ⟨B,c⟩ := V.cut (C V) (push Y (push R (push H (push V.omega (V.env a)))))
      (fun s => Appeared V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0))
      (by unfold Appeared; int16410)
    change ∀ x, V.mem x B ↔ V.mem x (C V) ∧ Appeared V Y R H V.omega a x at c
    refine ⟨B,(V.laws.power_spec _ _).mpr (fun _ t => ((c _).mp t).1),?_⟩
    intro x
    exact ⟨fun t => ((c _).mp t).2,fun t => (c _).mpr ⟨(V.laws.power_spec _ _).mpr t.1,t⟩⟩)
  exact ⟨F,m,d⟩

def rowOf (V : ZFCModel.{0}) (F i x : V.obj) :=
  ∃ u, V.atPair F i u ∧ V.mem x u

theorem Appearing.contains (d : Appearing V Y R H F) (i : V.mem a V.omegaTwo)
    (m : V.mem x (V.app F a)) : V.mem x (C V) :=
  (V.laws.power_spec _ _).mp (d.graph.2 _ i).1 _ m

theorem Appearing.row (d : Appearing V Y R H F) (i : V.mem a V.omegaTwo) :
    rowOf V F a x ↔ V.mem x (V.app F a) := by
  constructor
  · rintro ⟨u,h,t⟩
    rwa [map_at d.graph h]
  exact fun t => ⟨_,(d.graph.2 _ i).2,t⟩

end IU13B2.Dyadic.InternalTree.Loom
