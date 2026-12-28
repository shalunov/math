import WeftTraceCut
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

def rootMark (V : ZFCModel.{0}) (Q₀ R₀ : V.obj) (G : Set V.obj) (k n : V.obj) :=
  ∃ p ∈ segment V G R₀, ∃ v, V.atPair p V.empty v ∧ MarkStem V k (interpret V Q₀ v) n

theorem marked_root (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (g : Generic (internalOrder s.it.orderOn) G) (W : Stock (s.world g))
    (tab : DyadicTables T D₀ V.empty s.site (s.before g) W) (k n : V.obj) :
    let e := checkInclusion s.site (s.before g)
    (∃ z ∈ s.active g W, MarkStem (s.world g) (e.j k) z (e.j n)) ↔ rootMark V Q₀ R₀ G k n := by
  intro e
  obtain ⟨j,t,u,_⟩ := zero_map s g
  have eq (p v) (a : p ∈ segment V G R₀) (l : V.atPair p V.empty v) :
      MarkStem V k (interpret V Q₀ v) n ↔
      MarkStem (s.world g) (e.j k) ((s.before g).name v) (e.j n) := by
    have m := mark_transfer j _ (e.j k) (e.j n) (tab.names _ (s.slot g a l))
    rw [u,u,t] at m
    exact m
  constructor
  · rintro ⟨_,⟨p,a,v,l,h⟩,i⟩
    exact ⟨p,a,v,l,(eq _ _ a l).mpr (mark_step h i)⟩
  rintro ⟨p,a,v,l,h⟩
  exact ⟨_,s.active_name g W tab a l,(eq _ _ a l).mp h⟩

theorem literal_zero (sys : System V P L T D₀ φ ψ)
    (h : Generic (internalOrder sys.iter.orderOn) I) (e : Inclusion V E) {t : E.obj}
    (j : LiteralAt sys h e k V.empty t) (l : Cut V P V.empty Q₀)
    (r : Cut V P (V.succ V.empty) R₀) (c : Cut V P J Q)
    (o : V.Ordinal J) (b : V.mem V.empty J) (u : segment V I Q = G) (n₀ : V.mem n V.omega) :
    E.mem (e.j n) t ↔ rootMark V Q₀ R₀ G k n := by
  obtain ⟨X,Y,s,_,_,_,_,m,a⟩ := j
  obtain ⟨W⟩ := stock_exists (s.world h)
  obtain ⟨_,_,_,z,_⟩ := m.evaluated h W
  have eq := V.laws.ext X Q₀ fun p => (s.left p).trans (l p).symm
  have eq' := V.laws.ext Y R₀ fun p => (s.right p).trans (r p).symm
  subst X Y G
  exact (a W _ n₀).trans ((marked_root s h W z k n).trans (by
    unfold rootMark
    rw [segment_twice r c (one_sub o b)]))

end IU13B2.Dyadic.InternalTree.Loom
