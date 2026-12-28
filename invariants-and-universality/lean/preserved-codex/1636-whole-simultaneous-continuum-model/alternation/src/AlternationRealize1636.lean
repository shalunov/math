import AlternationMarked1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Alternation
open Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

variable {s : Letters G} {G' : GroupCode V} {D' : V.obj → Point G'}
    {r t : Seq G} {u' v' : Point G'}

structure Realizes (s : Letters G) (X : V.obj) (D' : V.obj → Point G') (r : Seq G) (u : Point G') : Prop where
  witness : ∃ x, V.mem x X ∧ D' x = u ∧ ∀ i, V.mem i V.omegaTwo → sectionAt G x i = r i

structure Reading (s : Letters G) (X : V.obj) (D' : V.obj → Point G') : Prop where
  df : InternalFn V (fun x => (D' x).v)
  eq : ∀ ⦃x y⦄, V.mem x X → V.mem y X → (D' x = D' y ↔ Related s x y)
  one : Realizes s X D' 1 1

theorem row_read (l : Line s) (a : V.mem (l.row i) X) (D' : V.obj → Point G') :
    Realizes s X D' (l.val i) (D' (l.row i)) :=
  ⟨_,a,rfl,fun _ h => l.value i h⟩

theorem Reading.equal (h : Reading s X D') (p : Realizes s X D' r u') (q : Realizes s X D' t v') :
    u' = v' ↔ Eqn s r t := by
  obtain ⟨x,a,rfl,c⟩ := p.witness
  obtain ⟨y,b,rfl,d⟩ := q.witness
  have e := Eqn.of_eq s c
  have f := Eqn.of_eq s d
  rw [h.eq a b]
  exact ⟨fun l => (e.symm.trans l).trans f,fun l => (e.trans l).trans f.symm⟩

theorem Reading.zero (h : Reading s X D') (p : Realizes s X D' r u') :
    u' = 1 ↔ Null s r := (h.equal p h.one).trans Eqn.one_iff

structure HasOps (s : Letters G) (X : V.obj) (D' : V.obj → Point G')
    (op : Point G' → Point G' → Point G') : Prop extends Reading s X D' where
  prod : ∀ {r t : Seq G} {u v}, Realizes s X D' r u → Realizes s X D' t v → Realizes s X D' (r*t) (u*v)
  br : ∀ {r t : Seq G} {u v}, Realizes s X D' r u → Realizes s X D' t v →
    Realizes s X D' (action s r t) (op u v)

variable {op : Point G' → Point G' → Point G'}
theorem Realizes.act (a : Realizes s X D' r u') (b : Realizes s X D' t v')
    (p : Part s K X μ) (l : V.mem k K) {w : Point G → Point G → Point G}
    (e : ∀ x y : Point G, μ k x.v y.v = (w x y).v)
    (j : ∀ x y, V.mem x X → V.mem y X → D' (rows V μ k x y) = op (D' x) (D' y)) :
    Realizes s X D' (zip w r t) (op u' v') := by
  obtain ⟨x,h,rfl,m⟩ := a.witness
  obtain ⟨y,g,rfl,n⟩ := b.witness
  refine ⟨_,p.closed _ l h g,j _ _ h g,?_⟩
  intro i hi
  rw [p.sig.row_at l (p.legal h) (p.legal g) e hi]
  unfold zip
  rw [m i hi,n i hi]

end Alternation
end Interval
end IU1636.Relative
