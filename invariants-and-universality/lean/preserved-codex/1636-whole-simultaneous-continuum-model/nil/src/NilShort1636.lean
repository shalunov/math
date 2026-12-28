import NilFactor1636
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
namespace Nil
open Multiplication Language
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

inductive Short (V : ZFCModel.{0}) where
  | zero
  | letter (i : V.obj) (hi : V.mem i V.omega)
  | prod (i j : V.obj) (hi : V.mem i V.omega) (hj : V.mem j V.omega)

def Short.eval (M o v : V.obj) : Short V → V.obj
  | .zero => o
  | .letter i _ => V.ev v i
  | .prod i j _ _ => op V M (V.ev v i) (V.ev v j)

theorem reduced (q : Equations.Valid V V.one n p) (hi : V.mem i n) :
    ∃ w : Short V, Evaluates V n p i (fun M o v => w.eval M o v) := by
  rcases normalize q _ hi with h|⟨j,hj,h⟩|⟨j,k,hj,hk,h⟩
  · exact ⟨.zero,h⟩
  · exact ⟨.letter j hj,h⟩
  exact ⟨.prod j k hj hk,h⟩

theorem represents (t : Table V.toSets X M) : Represents V X M (op V M) :=
  ⟨t,fun _ _ a b => (ev_map (table_map.mp t) (pair_mem a b)).symm⟩

theorem opDF (V : ZFCModel.{0}) (M : V.obj) : Binary V (op V M) := by
  intro _ _ _ _ a b
  exact (DF.const _ M).ev (a.ordered b)

structure Object (V : ZFCModel.{0}) (E X o M : V.obj) : Prop where
  table : Table V.toSets X M
  assoc : Assoc V X (op V M)
  zero : Zero V X (op V M) o
  sat : Equations.Satisfies V V.one E X o (fun _ => op V M)

theorem object : Object V E X o M ↔ Model V.toSets E X M o := by
  constructor
  · intro h
    exact (represents h.table).model.mpr ⟨h.assoc,h.zero,h.sat⟩
  intro h
  obtain ⟨a,z,s⟩ := (represents h.1.1).model.mp h
  exact ⟨h.1.1,a,z,s⟩

theorem Object.closed (h : Object V E X o M) : OnSet V X (op V M) :=
  (represents h.table).closed

def Law (V : ZFCModel.{0}) (E : V.obj) :=
  ∀ X o M, Object V E X o M → Triple V X o (op V M)

def Identity (V : ZFCModel.{0}) (E : V.obj) (w t : Short V) :=
  ∀ X o M, Object V E X o M → ∀ v, V.Map v V.omega X → w.eval M o v = t.eval M o v

theorem identities (h : Law V E) (q : Equations.Valid V V.one n p)
    (e : V.mem (datum V n p i j) E) (hi : V.mem i n) (hj : V.mem j n)
    {w t : Short V} (a : Evaluates V n p i (fun M o v => w.eval M o v))
    (b : Evaluates V n p j (fun M o v => t.eval M o v)) : Identity V E w t := by
  intro X o M x v m
  have d : Equations.Ternary V (fun _ => op V M) := by intro _ _ _ _ _ _; exact opDF V M
  obtain ⟨r,c⟩ := Equations.total d x.zero.1 (fun _ _ => x.closed) m q
  have z : Data V n p X o M v r := ⟨x.closed,x.assoc,x.zero,h _ _ _ x,m,c⟩
  exact (a _ _ _ _ _ z).symm.trans ((x.sat n p i j e q hi hj v r m c).trans (b _ _ _ _ _ z))

end Nil
end Interval
end IU1636.Relative
