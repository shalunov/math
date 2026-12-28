import WeftOneGraph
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

/-- From an actual trace in the omega-one extension to the two forcing
tests on one positive countable iteration. The relation A is not a test
argument. The section at x is supplied by a single ground circuit code. -/
theorem graph_tests [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (k : Cut V P V.omegaOne Q) (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    (w : constraints V D) (r : V.Map f (C V) D) (A : V.obj) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ Q₀ R₀, ∃ s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty, (∃ N Y U S, Mounted s N Y U S) ∧
    ∃ series v H, OnOld V Q₀ R₀ G e series v H ∧
      (∀ x, V.mem x (C V) → ∃ y, V.mem y (C V) ∧ e.j y = E.app v (e.j x)) ∧
    ∀ z, graphPoint V A f e v z →
    ∃ a R, V.mem a V.omegaOne ∧ V.mem V.empty a ∧ Count V a ∧ ∃ l : Cut V P a R,
      ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn l)) (segment V G R),
        let N := Cross.graph (cut_order sys.iter.orderOn l)
        ∃ j : Inclusion (extension N h) E,
          (∀ i, j.j ((checkInclusion N h).j i) = e.j i) ∧
          ∃ p τ, p ∈ segment V G R ∧ j.j (h.name τ) = z ∧ TraceCondition N Q₀ R₀ A f τ p ∧
            ∃ t q B, readsGraph N t Q₀ R₀ p q τ ∧ TwoTests N A f B t := by
  intro E e
  obtain ⟨Q₀,b⟩ := cut_exists V P V.empty
  obtain ⟨R₀,d⟩ := cut_exists V P (V.succ V.empty)
  have m := V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1
  have j₀ := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ m
  obtain ⟨s,N',Y,U,S,y⟩ := mount sys j₀ b d
  obtain ⟨series,v,H,c,o⟩ := one_graph sys k s M g
  refine ⟨Q₀,R₀,s,⟨N',Y,U,S,y⟩,series,v,H,c,o,?_⟩
  intro z p₀
  obtain ⟨a,R,i,n,c₀,l,h,j,t,p,τ,d₀,u,sg⟩ :=
    trace_cut sys k M g d w r z ((graph_point e c o z).mp p₀)
  exact ⟨a,R,i,n,c₀,l,h,j,t,p,τ,d₀,u,sg,two_tests sys l i n s y _ sg⟩

end IU13B2.Dyadic.InternalTree.Loom
