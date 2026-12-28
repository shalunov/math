import WeftTwoTests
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

def readsGraph (M : Presentation O) (a : GraphReader V) (Q₀ R₀ p q τ : V.obj) :=
  Refines O q p ∧ (∃ K b v, runs a (diagonal V) K b v) ∧
  ∀ {G : Set V.obj}, ∀ g : Generic O G,
    let E := extension M g
    let e := checkInclusion M g
    (∃ K b v, runs a e K b v) ∧ (∃ t, inputTape M g a t) ∧
    ∀ K b v t, runs a e K b v → inputTape M g a t →
      (q ∈ G → E.mem t K) ∧ (E.mem t K → p ∈ G ∧ g.name τ = E.app b t) ∧
      ∀ x y, V.mem x (C V) → V.mem y (C V) →
        (rootValue V Q₀ R₀ G x y ↔
          Pass E E.omega (C E) (e.j a.tags) E.empty E.empty (e.j x) (e.j y) (E.app v t))

theorem test_sound (M : Presentation O) {a : GraphReader V}
    (j : readsGraph M a Q₀ R₀ p q τ) (h : TraceCondition M Q₀ R₀ A f τ p)
    (g : Generic O G) (m : V.mem x (C V)) (n : V.mem y (C V))
    (z : positiveTest M g a x y (V.app f x) β) : V.atPair A x y ↔ β := by
  obtain ⟨K,b,v,t,d,i,k,r,u⟩ := z
  obtain ⟨_,w,c⟩ := (j.2.2 g).2.2 K b v t d i
  obtain ⟨l,e⟩ := w k
  have y₀ := (h.2 g l).2 x y m n ((c x y m n).mpr r)
  exact y₀.trans (e.symm ▸ u)

theorem test_below (M : Presentation O) {a : GraphReader V}
    (j : readsGraph M a Q₀ R₀ p q τ) (h : TraceCondition M Q₀ R₀ A f τ p)
    (g : Generic O G) (m : V.mem x (C V)) (n : V.mem y (C V))
    (z : V.atPair A x y ↔ β) (w : q ∈ G) (l : rootValue V Q₀ R₀ G x y) :
    positiveTest M g a x y (V.app f x) β := by
  obtain ⟨⟨K,b,v,d⟩,⟨t,i⟩,k⟩ := j.2.2 g
  obtain ⟨r,u,c⟩ := k K b v t d i
  obtain ⟨p₀,e⟩ := u (r w)
  refine ⟨K,b,v,t,d,i,r w,(c x y m n).mp l,?_⟩
  have y₀ := (h.2 g p₀).2 x y m n l
  exact e ▸ (y₀.symm.trans z)

end IU13B2.Dyadic.InternalTree.Loom
