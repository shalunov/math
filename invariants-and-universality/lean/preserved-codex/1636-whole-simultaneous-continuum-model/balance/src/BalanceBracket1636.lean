import BalanceNative1636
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
namespace Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

namespace Guest
variable {s : Letters G} (u' : Guest s K E A X Y f I μ)

open Derivation (Ring Scaled)
variable {R' : Ring V} {s' : Letters R'.G}

theorem bracket (g : Guest s' L E S X Y f I μ) (w : Scaled R' K A B e L E μ) :
    Derivation.Bracket V.toSets Y (base R'.G f) (law V f I μ V.one) (law V f I μ V.empty) := by
  have add : V.mem V.one L := (w.alphabet _).mpr (.inr (.inl rfl))
  have mul := symbol_mul w.alphabet
  have a (x y : Point R'.G) : μ V.one x.v y.v = (x*y).v := (w.agr _ _ x.mem y.mem).2.1
  have m (x y : Point R'.G) : μ V.empty x.v y.v = (R'.br x y).v := (w.agr _ _ x.mem y.mem).1
  have plus {x y} {u v} (i : g.Lifts x u) (j : g.Lifts y v) :=
    i.op j add (w:=(· * ·)) a
  have br {x y} {u v} (i : g.Lifts x u) (j : g.Lifts y v) :=
    i.op j mul (w:=R'.br) m
  constructor
  · intro x h
    obtain ⟨_,p⟩ := g.lift h
    exact (br p p).eq g.zero fun _ => R'.self _
  intro x y z hx hy hz
  obtain ⟨_,p⟩ := g.lift hx
  obtain ⟨_,q⟩ := g.lift hy
  obtain ⟨_,r⟩ := g.lift hz
  exact ⟨(br p (plus q r)).eq (plus (br p q) (br p r)) (fun _ => R'.addR _ _ _),
    (br (plus p q) r).eq (plus (br p r) (br q r)) (fun _ => R'.addL _ _ _),
    (br p (br q r)).eq (plus (br (br p q) r) (br q (br p r))) (fun _ => R'.jacobi _ _ _)⟩

theorem lie (g : Guest s' L E S X Y f I μ) (w : Scaled R' K A B e L E μ) :
    ∃ P J N, Derivation.Lie V.toSets Y P (base R'.G f) J N ∧
      Represents V Y P (law V f I μ V.one) ∧ Represents V Y N (law V f I μ V.empty) ∧
      ∀ x y, V.mem x Y → V.mem y Y → V.app J x = law V f I μ V.two x y := by
  have add : V.mem V.one L := (w.alphabet _).mpr (.inr (.inl rfl))
  have neg : V.mem V.two L := (w.alphabet _).mpr (.inr (.inr (.inl rfl)))
  have mul := symbol_mul w.alphabet
  have a (x y : Point R'.G) : μ V.one x.v y.v = (x*y).v := (w.agr _ _ x.mem y.mem).2.1
  obtain ⟨P,J,h,p,j⟩ := g.present add neg a (fun x y => (w.agr _ _ x.mem y.mem).2.2)
  obtain ⟨N,n⟩ := g.table mul
  have plus := g.image.stable _ add
  have prod := g.image.stable _ mul
  have e := g.bracket w
  refine ⟨P,J,N,⟨h,?_,n.table,?_,?_⟩,p,n,j⟩
  · intro x y u v
    rw [p.same u v,p.same v u]
    obtain ⟨i,q⟩ := g.lift u
    obtain ⟨k,r⟩ := g.lift v
    exact (q.op r add (w:=(· * ·)) a).by_value (r.op q add (w:=(· * ·)) a)
      fun t => R'.comm _ _ (i t).mem (k t).mem
  · intro x u
    rw [n.same u u,e.1 x u]
  intro x y z u v t
  rw [p.same v t,p.same u v,n.same v t,n.same u v,n.same u t,
    n.same u (plus v t),n.same (plus u v) t,p.same (prod u v) (prod u t),
    p.same (prod u t) (prod v t),n.same u (prod v t),n.same (prod u v) t,n.same v (prod u t),
    p.same (prod (prod u v) t) (prod v (prod u t))]
  exact e.2 _ _ _ u v t

end Guest
end Balance
end Interval
end IU1636.Relative
