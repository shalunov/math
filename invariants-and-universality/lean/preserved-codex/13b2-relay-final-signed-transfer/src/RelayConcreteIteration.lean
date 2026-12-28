import RelayConcreteInduction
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

theorem concrete_iteration [Countable V.obj] (sys : System V P L T D₀ φ ψ) (d₀ : Offset V a f)
    (d : Cut V P a Q) (N : Presentation (internalOrder (cut_order sys.iter.orderOn d)))
    (b : Generic (internalOrder (cut_order sys.iter.orderOn d)) I)
    (t : (checkInclusion N b).j V.omegaTwo = (extension N b).omegaTwo)
    {X : (extension N b).obj}
    (w : Residual V P a I (checkInclusion N b) X)
    {P' L' S K g : (extension N b).obj} {φ' ψ' : Formula}
    (sys' : System (extension N b) P' L' S K φ' ψ')
    (k : reverseGraph (extension N b) g ((checkInclusion N b).j f)) (hc : CH V) :
    let e := checkInclusion N b
    let M := mountedSite (w.orderOn sys.iter.orderOn)
    let M' := mountedSite sys'.iter.orderOn
    TwoWays M M' g (e.j f) (extension N b).omegaTwo (extension N b).omegaTwo := by
  intro e M M'
  have c : Cut (extension N b) P' (e.j V.omegaTwo) P' := by
    rw [t]; exact cut_full_order sys'.iter
  have r := concrete_ways sys d₀.last (.inr rfl) (.inr rfl) d N b t (cut_full_order sys.iter)
    w sys' c k (fun x h => concrete_induction sys d₀ d N b t w sys' k hc x (t ▸ h)) hc
  change TwoWays M M' g (e.j f) (e.j V.omegaTwo) (e.j V.omegaTwo) at r
  rw [t] at r
  exact r

end IU13B2.Dyadic.InternalTree.Loom
