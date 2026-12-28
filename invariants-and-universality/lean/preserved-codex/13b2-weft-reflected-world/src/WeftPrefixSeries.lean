import WeftRootSeries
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

def OnOld (V : ZFCModel.{0}) (Q₀ R₀ : V.obj) (G : Set V.obj) (j : Inclusion V E)
    (r v H : E.obj) :=
  Series E r ∧ LimitGraph E r v ∧ ContinuousCover E r v H ∧ ZeroRule E v ∧
    ∀ x y, V.mem x (C V) → (rootValue V Q₀ R₀ G x y ↔ E.app v (j.j x) = j.j y)

theorem prefix_series (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (c : Cut V P J Q) (i : V.mem J V.omegaOne)
    (n : V.mem V.empty J) (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn c)) G) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ r v H, OnOld V Q₀ R₀ G e r v H ∧ ∀ x, V.mem x (C V) →
      ∃ y, V.mem y (C V) ∧ e.j y = E.app v (e.j x) := by
  intro E e
  obtain ⟨U,w⟩ := truncation sys.iter c
  obtain ⟨b,_,_,_,_,a⟩ := short_mount sys c s.here n (ord_mem V.laws.omegaOne_spec.1.1 i)
    s.left s.right w
  obtain ⟨_,_,_,r,v,H,_,u,t,k⟩ := root_series b a M g
  refine ⟨r,v,H,⟨u.1,u.2.1,u.2.2.1,t,k⟩,?_⟩
  intro x x₀
  obtain ⟨y,y₀,j,_⟩ := root_total b a g x₀
  exact ⟨y,y₀,((k x y x₀).mp j).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
