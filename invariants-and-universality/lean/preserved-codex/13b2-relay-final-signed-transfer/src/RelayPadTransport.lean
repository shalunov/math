import RelayPadMatched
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

variable {r t : GraphReader V}

theorem matchedObserver.up (a : matchedObserver V J Q R X r t) (d₀ : V.Map r.listing V.omega A) (e : Inclusion V E) :
    matchedObserver E (e.j J) (e.j Q) (e.j R) (e.j X) (moveReader e r) (moveReader e t) := by
  refine ⟨a.tosameMachine.above e,?_,?_,?_⟩
  · intro i k
    obtain ⟨_,m,rfl⟩ := (digit e _).mp k
    obtain ⟨_,z⟩ := a.places _ m
    exact ⟨_,(e.graph _ _ _).mpr z⟩
  · intro i k
    obtain ⟨_,m,rfl⟩ := (e.members _ _).mp k
    exact (e.mem _ _).mpr (a.width _ m)
  intro i b n k l s d w
  obtain ⟨_,m,rfl⟩ := (digit e _).mp k
  obtain ⟨_,h,rfl⟩ := (digit e _).mp d
  obtain ⟨_,_,_,_,rfl⟩ := pair_origin e d₀ l
  exact a.quiet _ _ _ m ((e.graph _ _ _).mp l) (fun v => s ((e.mem _ _).mpr v)) h
    (enabledCell.down e w)

theorem matchedObserver.tape (a : matchedObserver V J Q R X r t)
    (h : LocalFilter V Q R U (SetOf V F))
    (d : tapeBits V V.omega X t.observer F t.grid t.listing B)
    (m : V.Map r.listing V.omega A) (l : V.sub J Z)
    (w : ∀ x n, V.mem n V.omega → V.mem x J → (ByWitness V t.observer F x n ↔ ByWitness V r.observer N x n))
    (p : ∀ x n, V.mem n V.omega → V.mem x Z → ¬V.mem x J → ¬ByWitness V r.observer N x n) :
    tapeBits V V.omega Z r.observer N r.grid r.listing B := by
  intro i x n e₀ j
  have u := (pair_domain m e₀).1
  rw [a.grid] at d
  by_cases y : V.mem x J
  · rw [d i x n ((a.listing i x u y).mpr e₀) j,and_iff_right (a.width _ y),
      and_iff_right (l _ y),w x n j y]
  obtain ⟨b,o⟩ := a.places i u
  rw [d i b n o j]
  exact iff_of_false (fun z => a.quiet _ _ _ u e₀ y j (signal_from_filter h z.1 o z.2))
    (fun z => p x n j z.1 y z.2)

end IU13B2.Dyadic.InternalTree.Loom
