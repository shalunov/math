import LoomCriterion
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
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}

variable {Z π₀ : V.obj} {forms : List Formula}

def AcceptsTuple (V : ZFCModel.{0}) (e : Inclusion V E) (ζ : Formula)
    (π Γ P A b π₀ d r X Y n : V.obj) (t : V.obj → E.obj) (I : Set V.obj) :=
  InternalTrace e A I ∧ (∀ p ∈ I, V.mem p A) ∧ Induces V e ζ π Γ P A t I ∧
    OnTrace V π₀ d r X Y n (Stream V b I)

theorem recognize (sys : System V P L T D₀ φ ψ)
    (h : Workbook V φ θ P L π k Γ) (c : Encodes θ Printed)
    (r₀ : Rise.Ready V P L A) (d₀ : BitGuard V ζ P L Γ A)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (s : Setup M H A U f S b π₀ τ d r v X Y Z forms) (n₀ : V.mem n V.omega) (l : V.app b n = p)
    (g : Generic (internalOrder sys.iter.orderOn) G) {t : V.obj → (extension M g).obj}
    (u : Induces V (checkInclusion M g) ζ π Γ P A t G) :
    AcceptsTuple V (checkInclusion M g) ζ π Γ P A b π₀ d r X Y n t I ↔
      I = Trace V A G ∧ p ∈ G ∧ Hits V P L A G := by
  have w : InternalTrace (checkInclusion M g) A G := ⟨_,fun _ _ => in_filter M g _⟩
  have y := true_test s.read s.masks s.old s.tests g
  constructor
  · rintro ⟨a,m,o,j,z⟩
    have z' := local_graph sys.iter.orderOn M ((Reading.pass_iff s.read s.masks m).mp z)
    have eq := same_filter sys h c r₀ d₀ g w a z' u o
    subst I
    rw [stream_sub s.read.domain] at z
    exact ⟨rfl,l ▸ j.2.2,(hits_graph sys.iter.orderOn M).mp (y.mp z)⟩
  rintro ⟨rfl,j,z⟩
  refine ⟨⟨filterObj M g,fun _ m => (in_filter M g _).trans (and_iff_right m).symm⟩,fun _ m => m.1,
    trace_induces sys h c r₀ d₀ g z u,?_⟩
  unfold OnTrace
  rw [stream_sub s.read.domain]
  exact ⟨⟨n₀,l.symm ▸ j⟩,y.mpr ((hits_graph sys.iter.orderOn M).mpr z)⟩

theorem reads_actual (sys : System V P L T D₀ φ ψ)
    (h : Workbook V φ θ P L π k Γ) (c : Encodes θ Printed)
    (r₀ : Rise.Ready V P L A) (d₀ : BitGuard V ζ P L Γ A)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (s : Setup M H A U f S b π₀ τ d r v X Y Z forms) (n₀ : V.mem n V.omega) (l : V.app b n = p)
    (g : Generic (internalOrder sys.iter.orderOn) G) {t : V.obj → (extension M g).obj}
    (u : Induces V (checkInclusion M g) ζ π Γ P A t G)
    (a : AcceptsTuple V (checkInclusion M g) ζ π Γ P A b π₀ d r X Y n t I) :
    p ∈ G ∧ ∀ i, V.mem i V.omega → ((extension M g).mem ((checkInclusion M g).j i) (g.name τ) ↔
      Scan V π₀ v (Stream V b I) i) := by
  obtain ⟨rfl,m,_⟩ := (recognize sys h c r₀ d₀ M s n₀ l g u).mp a
  have z := a.2.2.2.2.2.2.2.2
  rw [stream_sub s.read.domain] at z ⊢
  exact ⟨m,s.read.digit g z⟩

end IU13B2.Dyadic.InternalTree.Loom
