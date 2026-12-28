import ShuttleFixedHullName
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def ReadsSubset (V : ZFCModel.{0}) {O : IU11121.Forcing.Order V.toSets}
    (M : Presentation O) (Q₀ R₀ B k q A τ : V.obj) :=
  (∀ i, V.mem i τ → ∃ x p, i = V.ordered x p) ∧
    ∀ {G}, ∀ g : Generic O G, q ∈ G → onHull V A Q₀ R₀ B k G (checkInclusion M g) (g.name τ)

theorem project_countable [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (a : Circuit V X Y Z F) (h : V.mem i X) (c : compiled V X Y K π i k) (b : V.Map k (C V) D)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (v : TraceCondition M Q₀ R₀ B k τ p)
    (l : V.mem J V.omegaOne) (r : V.mem V.empty J) (j : Cut V P J Q)
    (M' : Presentation (internalOrder (cut_order sys.iter.orderOn j)))
    (d : Bank13B2.Prefix V p J q) (u : Count V A) :
    ∃ σ, ReadsSubset V M' Q₀ R₀ B k q A σ := by
  obtain ⟨σ,m,w⟩ := fixed_hull_name M' Q₀ R₀ A B b
  refine ⟨σ,m,?_⟩
  intro G g y
  have z := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ l
  obtain ⟨I,g',eq,h'⟩ := lift_given sys.iter z j g v.1 d y
  obtain ⟨e,law⟩ := extension_along M g' M' g eq
  obtain ⟨_,_,_,t,tot⟩ := prefix_series s j l r sys M' g
  have old := cut_inside s.right j (one_sub (ord_mem V.laws.omegaOne_spec.1.1 l) r)
  have q' := v.2 g' h'
  have z' : onHull V A Q₀ R₀ B k G (checkInclusion M g') (g'.name τ) := by
    rw [←eq]
    exact ⟨q'.1,fun _ _ _ d₁ d₂ e₁ => q'.2 _ _ d₁ d₂ ((root_segment old).mp e₁)⟩
  obtain ⟨_,v'⟩ := descend_signed t tot a h c b u e _ law z'
  exact w g _ v'

end IU13B2.Dyadic.InternalTree.Loom
