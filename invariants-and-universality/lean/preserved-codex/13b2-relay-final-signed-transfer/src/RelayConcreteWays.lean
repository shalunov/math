import RelayConcreteReturn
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

theorem concrete_ways [Countable V.obj] (sys : System V P L T D₀ φ ψ) (s : MatchedEnds V a f i j)
    (h : finalOrLess V i) (h' : finalOrLess V j)
    (d : Cut V P a Q) (N : Presentation (internalOrder (cut_order sys.iter.orderOn d)))
    (b : Generic (internalOrder (cut_order sys.iter.orderOn d)) I)
    (t : (checkInclusion N b).j V.omegaTwo = (extension N b).omegaTwo)
    (c : Cut V P j R) {X : (extension N b).obj}
    (w : Residual V R a I (checkInclusion N b) X)
    {P' L' S K Y g : (extension N b).obj} {φ' ψ' : Formula}
    (sys' : System (extension N b) P' L' S K φ' ψ') (c' : Cut (extension N b) P' ((checkInclusion N b).j i) Y)
    (k : reverseGraph (extension N b) g ((checkInclusion N b).j f))
    (ih : ∀ z, (extension N b).mem z ((checkInclusion N b).j i) →
      levelWorks (extension N b) X ((checkInclusion N b).j L) Y L' g ((checkInclusion N b).j f)
        ((extension N b).app ((checkInclusion N b).j f) z) z) (hc : CH V) :
    let e := checkInclusion N b
    let M := mountedSite (w.orderOn (cut_order sys.iter.orderOn c))
    let M' := mountedSite (cut_order sys'.iter.orderOn c')
    TwoWays M M' g (e.j f) (e.j j) (e.j i) := by
  intro e M M'
  have z := s.above e t
  have : Countable (extension N b).obj := extension_countable N b
  obtain ⟨v,v'⟩ := level_concrete sys s h h' d N b t c w sys' c' k ih
  exact v.result v' (fun _ n => ⟨_,(z.map.2 _ (z.small _ n)).2⟩)
    (concrete_strict sys s h h' d N b t c w sys' c' k ih hc) (concrete_return sys s h h' d N b t c w sys' c' k ih hc)

end IU13B2.Dyadic.InternalTree.Loom
