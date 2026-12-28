import RelayFreshPart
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

theorem fresh_segment [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (h : finalOrLess V i) (c : Cut V P i X) (d : Cut V P x Q) (l : V.mem x i) :
    OpenSegment (mountedSite (cut_order sys.iter.orderOn c))
      (Cross.graph (cut_order sys.iter.orderOn d)) T D₀ x := by
  have o := ord_mem h.ord l
  refine ⟨?_,o,?_,?_,fresh_reads sys (h.sub _ l) d,?_,?_⟩
  · rw [graph_carrier]; exact cut_under c d (h.ord.1 _ l)
  · rw [graph_carrier]; exact fun b => (level_part sys.iter h c d l b).2
  · rw [graph_carrier]; exact fun b => (level_part sys.iter h c d l b).1
  · rw [graph_carrier]
    intro G b t
    exact fresh_observes (e := checkInclusion (mountedSite (cut_order sys.iter.orderOn c)) b) (G₀ := filterObj (mountedSite (cut_order sys.iter.orderOn c)) b) sys h c d l b (filter_mem _ b) t
  rw [graph_carrier]
  exact fun _ _ => level_permit sys.iter c d o

end IU13B2.Dyadic.InternalTree.Loom
