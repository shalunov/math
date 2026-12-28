import WeftSignedPossibility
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

theorem one_graph (sys : System V P L T D₀ φ ψ)
    (c : Cut V P V.omegaOne Q) (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn c)) G) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ r v H, OnOld V Q₀ R₀ G e r v H ∧ ∀ x, V.mem x (C V) →
      ∃ y, V.mem y (C V) ∧ e.j y = E.app v (e.j x) := by
  intro E e
  obtain ⟨U,w⟩ := truncation sys.iter c
  have o := V.laws.omegaOne_spec.1.1
  have n := o.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1
  obtain ⟨b,_,_,_,_,a⟩ := short_mount sys c s.here n o s.left s.right w
  obtain ⟨_,_,_,r,v,H,_,u,t,k⟩ := root_series b a M g
  refine ⟨r,v,H,⟨u.1,u.2.1,u.2.2.1,t,k⟩,?_⟩
  intro x x₀
  obtain ⟨y,y₀,j,_⟩ := root_total b a g x₀
  exact ⟨y,y₀,((k x y x₀).mp j).symm⟩

def graphPoint (V : ZFCModel.{0}) (A f : V.obj) (e : Inclusion V E) (v t : E.obj) :=
  E.mem t (C E) ∧ ∀ x, V.mem x (C V) →
    (E.atPair (e.j A) (e.j x) (E.app v (e.j x)) ↔ testPoint E (e.j (V.app f x)) t)

theorem graph_point (j : Inclusion V E) {r v H : E.obj} (b : OnOld V Q₀ R₀ G j r v H)
    (o : ∀ x, V.mem x (C V) → ∃ y, V.mem y (C V) ∧ j.j y = E.app v (j.j x))
    (t : E.obj) : graphPoint V A f j v t ↔ GraphTrace V Q₀ R₀ A f G j t := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro a x y m _ i
    have k := a x m
    rw [(b.2.2.2.2 x y m).mp i,j.graph] at k
    exact k
  intro a x m
  obtain ⟨y,h,e⟩ := o x m
  rw [←e,j.graph]
  exact a x y m h ((b.2.2.2.2 _ _ m).mpr e.symm)

end IU13B2.Dyadic.InternalTree.Loom
