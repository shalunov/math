import IntervalTranslation1636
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

namespace Language
open Multiplication
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

variable {op : V.obj → V.obj → V.obj}

structure Represents (V : ZFCModel.{0}) (X M : V.obj) (op : V.obj → V.obj → V.obj) : Prop where
  table : Table V.toSets X M
  same : ∀ ⦃x y⦄, V.mem x X → V.mem y X → V.productAt M x y = op x y

theorem native (h : Table V.toSets X M) : Represents V X M (mul V (V.ordered X M)) :=
  ⟨h,fun _ _ a b => tableDF h a b⟩

theorem tabulate (b : Binary V op) (c : OnSet V X op) : ∃ M, Represents V X M op := by
  obtain ⟨M,m,w⟩ := V.func (sq V X) X (fun t => op (π₀ V t) (π₁ V t))
    (b (fieldDF V false (DF.input V)) (fieldDF V true (DF.input V)))
    (fun _ h => c (first h) (second h))
  refine ⟨M,table_map.mpr m,?_⟩
  intro x y hx hy
  rw [IU16410.Sets.productAt,←ev_map m (pair_mem hx hy),w _ (pair_mem hx hy),π₀_pair,π₁_pair]

theorem Represents.closed (h : Represents V X M op) : OnSet V X op := by
  intro x y hx hy
  rw [←h.same hx hy]
  exact ((table_map.mp h.table).2 _ (pair_mem hx hy)).1

theorem Represents.semi (h : Represents V X M op) (x : ∃ x, V.mem x X) :
    Semigroup V.toSets X M ↔ Assoc V X op := by
  refine ⟨fun a => ?_,fun a => ⟨h.table,x,?_⟩⟩
  · intro i j k b c d
    have t := a.2.2 i j k b c d
    rw [h.same b c,h.same c d,h.same (h.closed b c) d,h.same b (h.closed c d)] at t
    exact t
  intro i j k b c d
  rw [h.same b c,h.same c d,h.same (h.closed b c) d,h.same b (h.closed c d),a b c d]

theorem Represents.model (h : Represents V X M op) :
    Model V.toSets E X M o ↔ Assoc V X op ∧ Zero V X op o ∧
      Equations.Satisfies V V.one E X o (fun _ => op) := by
  have w := equations (V:=V) (K:=V.one) (X:=X) (E:=E) (o:=o)
    (μ:=fun _ => V.productAt M) (ν:=fun _ => op) (fun _ _ _ _ a b => h.same a b)
  constructor
  · rintro ⟨m,t,d,r⟩
    refine ⟨(h.semi m.2.1).mp m,⟨t,fun x a => ?_⟩,w.mp r⟩
    rw [←h.same t a,←h.same a t]
    exact d x a
  rintro ⟨m,⟨t,d⟩,r⟩
  refine ⟨(h.semi ⟨o,t⟩).mpr m,t,fun x a => ?_,w.mpr r⟩
  rw [h.same t a,h.same a t]
  exact d x a

end Language
end Interval
end IU1636.Relative
