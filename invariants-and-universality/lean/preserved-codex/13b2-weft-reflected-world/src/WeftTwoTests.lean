import WeftTapePass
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

/-- Parameters of the test on one real encoding the tuple of stems.
The graph under investigation and the name being read are not arguments. -/
structure GraphReader (V : ZFCModel.{0}) where
  grid : V.obj
  nodes : V.obj
  wires : V.obj
  labels : V.obj
  order : V.obj
  index : V.obj
  dense : V.obj
  reply : V.obj
  domain : V.obj
  edges : V.obj
  bits : V.obj
  start : V.obj
  listing : V.obj
  observer : V.obj
  tags : V.obj
  zero : V.obj

def runs (a : GraphReader V) (e : Inclusion V E) (K b v : E.obj) :=
  OutputTest E (e.j a.grid) (e.j a.nodes) (e.j a.wires) (e.j a.labels) (e.j a.order)
    (e.j a.index) (e.j a.dense) (e.j a.reply) (e.j a.domain) (e.j a.edges)
    (e.j a.bits) (e.j a.start) K b ∧ Playback E (e.j a.grid) (e.j a.zero) v

def inputTape (M : Presentation O) (g : Generic O G) (a : GraphReader V) (t : (extension M g).obj) :=
  let E := extension M g
  let e := checkInclusion M g
  E.mem t (C E) ∧ ∃ Z, Collects E (e.j V.omegaTwo) (e.j a.observer) (filterObj M g) Z ∧
    TapeOf E (e.j a.grid) (e.j a.listing) Z t

def positiveTest (M : Presentation O) (g : Generic O G) (a : GraphReader V)
    (x y u : V.obj) (β : Prop) :=
  let e := checkInclusion M g
  ∃ K b v t, runs a e K b v ∧ inputTape M g a t ∧
    pointTest (extension M g) K b v (e.j a.tags) (e.j x) (e.j y) (e.j u) β t

def possible (M : Presentation O) (a : GraphReader V) (x y u : V.obj) (β : Prop) :=
  ∃ q, O.valid q ∧ ∀ {G : Set V.obj}, ∀ g : Generic O G, q ∈ G → positiveTest M g a x y u β

theorem runs_borel (a : GraphReader V) (e : Inclusion V E) (w : constraints V D)
    {K b v : E.obj} (c : runs a e K b v) (x y : V.obj) (m : V.mem u D) (β : Prop) :
    Event E (pointTest E K b v (e.j a.tags) (e.j x) (e.j y) (e.j u) β) :=
  point_borel c.1.1 c.1.2.1 c.2.1 (constraints_up w e) ((e.mem _ _).mpr m) _ _ _ _

theorem collects_unique (a : Collects V J B F x) (b : Collects V J B F y) : x = y := by
  apply graph_ext a.1 b.1
  intro i m
  exact V.laws.ext _ _ fun n => (a.2 i m n).trans (b.2 i m n).symm

end IU13B2.Dyadic.InternalTree.Loom
