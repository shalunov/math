import WeftGraphReader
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

theorem signed_possibility [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (c : Cut V P J Q) (i : V.mem J V.omegaOne) (j : V.mem V.empty J)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (m : Mounted s N₀ Y₀ U₀ S₀)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : TraceCondition M Q₀ R₀ A f τ p) :
    ∃ a q B, readsGraph M a Q₀ R₀ p q τ ∧ Count V B ∧
      ∀ x y, V.mem x (C V) → ¬ V.mem x B → V.mem y (C V) →
        ∀ β : Prop, possible M a x y (V.app f x) β ↔ (V.atPair A x y ↔ β) := by
  obtain ⟨a,q,r⟩ := graph_reader sys c i j s M h
  obtain ⟨B,b,d⟩ := root_change s m c i j r.1.1
  refine ⟨a,q,B,r,b,?_⟩
  intro x y hx nx hy β
  constructor
  · rintro ⟨w,l,t⟩
    obtain ⟨G,g,k⟩ := generate _ l
    exact test_sound M r h g hx hy (t g k)
  intro k
  obtain ⟨w,l,t⟩ := d x y hx nx hy
  exact ⟨w,l.1,fun {_} g c => test_below M r h g hx hy k (g.weaker _ c _ l) (t g c)⟩

def TwoTests (M : Presentation O) (A f B : V.obj) (a : GraphReader V) :=
  Count V B ∧ ∀ x y, V.mem x (C V) → ¬V.mem x B → V.mem y (C V) →
    (V.atPair A x y ↔ possible M a x y (V.app f x) True) ∧
    (¬V.atPair A x y ↔ possible M a x y (V.app f x) False)

theorem two_tests [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (c : Cut V P J Q) (i : V.mem J V.omegaOne) (j : V.mem V.empty J)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (m : Mounted s N₀ Y₀ U₀ S₀)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : TraceCondition M Q₀ R₀ A f τ p) :
    ∃ a q B, readsGraph M a Q₀ R₀ p q τ ∧ TwoTests M A f B a := by
  obtain ⟨a,q,B,t,b,v⟩ := signed_possibility sys c i j s m M h
  refine ⟨a,q,B,t,b,?_⟩
  intro x y hx nx hy
  have u := v x y hx nx hy
  exact ⟨((u True).trans (iff_of_eq (iff_true _))).symm,
    ((u False).trans (iff_of_eq (iff_false _))).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
