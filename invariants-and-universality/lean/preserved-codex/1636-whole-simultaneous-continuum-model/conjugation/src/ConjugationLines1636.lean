import ConjugationRealization1636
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
namespace Conjugation
open Multiplication Language
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

structure Line (G : GroupCode V) where
  val : V.obj → V.obj → Point G
  df : Binary V (fun i t => (val i t).v)

namespace Line
variable {G : GroupCode V}
def row (a : Line G) (i : V.obj) := vec V (grid V) fun t => (a.val i t).v

theorem atDF (a : Line G) (i) : InternalFn V (fun t => (a.val i t).v) := by
  intro _ _ _ d
  exact a.df (DF.const _ i) d

theorem rowDF (a : Line G) : InternalFn V a.row := by
  intro _ _ f d
  exact vectorsDF (φ:=fun z t => (a.val (f z) t).v) (fun _ => a.atDF _)
    (a.df d.up.up (DF.here _))

theorem map (a : Line G) (i : V.obj) : V.Map (a.row i) (grid V) G.carrier :=
  vector (a.atDF _) fun _ _ => (a.val _ _).mem

theorem value (a : Line G) (s : Part G Y) (h : V.mem (a.row i) Y) (ht : V.mem t (grid V)) :
    s.pt ht h = a.val i t :=
  Point.ext (read (a.atDF i) (fun _ _ => (a.val _ _).mem) ht)

def switch (c : Switch V) (a b : Line G) : Line G where
  val i t := if c.bit i t then a.val i t else b.val i t
  df := by
    intro _ _ _ _ m n
    simp only [apply_ite Point.v]
    exact branch (c.definable m.up n.up) (a.df m n) (b.df m n)

def const (x : Point G) : Line G where
  val _ _ := x
  df := by intro _ _ _ _ _ _;exact DF.const _ _

def role (c : Switch V) (x : Point G) : Line G := switch c (const x) (const 1)

theorem role_at (c : Switch V) (x : Point G) (i t) :
    (role c x).val i t = if c.bit i t then x else 1 := rfl

def lower (V : ZFCModel.{0}) (F : V.obj) : Switch V where
  bit i t := Right V F (π₀ V t) (π₁ V t) i
  definable := by
    intro _ _ _ _ a b
    exact DP.some (((Multiplication.active V F).definable (DF.here _) b.up).both
      ((DP.mem a.up (DF.here _)).both (DP.atPair (DF.const _ F) a.up (DF.here _))))

end Line

end Conjugation
end Interval
end IU1636.Relative
