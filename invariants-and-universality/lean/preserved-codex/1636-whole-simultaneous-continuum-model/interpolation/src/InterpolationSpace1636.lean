import AlternationRelative1636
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
namespace Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

structure Scalars (V : ZFCModel.{0}) where
  base : V.obj
  A : V.obj
  B : V.obj
  z : V.obj
  e : V.obj
  ok : Field V.toSets base A B z e

variable {s : Scalars V}
namespace Scalars
variable (s : Scalars V)
abbrev add := V.productAt s.A
abbrev mul := V.productAt s.B

theorem zero : V.mem s.z s.base := s.ok.2.2.1
theorem one : V.mem s.e s.base := s.ok.2.2.2.1
theorem plus (u : V.mem a s.base) (v : V.mem b s.base) : V.mem (s.add a b) s.base :=
  field_closed s.ok.1 u v
theorem times (u : V.mem a s.base) (v : V.mem b s.base) : V.mem (s.mul a b) s.base :=
  field_closed s.ok.2.1 u v
theorem neg (u : V.mem a s.base) : ∃ b, V.mem b s.base ∧ s.add a b = s.z :=
  (s.ok.2.2.2.2.2.1 a u).2.2.1
theorem inverse (u : V.mem a s.base) (v : a ≠ s.z) : ∃ b, V.mem b s.base ∧ s.mul b a = s.e := by
  obtain ⟨b,h,e⟩ := (s.ok.2.2.2.2.2.1 a u).2.2.2 v
  exact ⟨b,h,(s.ok.2.2.2.2.2.2.1 b a h u).2.trans e⟩
end Scalars

structure Space (s : Scalars V) where
  X : V.obj
  O : V.obj
  plus : V.obj → V.obj → V.obj
  scale : V.obj → V.obj → V.obj
  dp : Binary V plus
  ds : Binary V scale
  zero : V.mem O X
  add : OnSet V X plus
  smul : ∀ ⦃a x⦄, V.mem a s.base → V.mem x X → V.mem (scale a x) X
  assoc : ∀ ⦃x y z⦄, V.mem x X → V.mem y X → V.mem z X →
    plus (plus x y) z = plus x (plus y z)
  comm : ∀ ⦃x y⦄, V.mem x X → V.mem y X → plus x y = plus y x
  right : ∀ ⦃x⦄, V.mem x X → plus x O = x
  inv : ∀ ⦃x⦄, V.mem x X → ∃ y, V.mem y X ∧ plus x y = O
  unit : ∀ ⦃x⦄, V.mem x X → scale s.e x = x
  prod : ∀ ⦃a b x⦄, V.mem a s.base → V.mem b s.base → V.mem x X →
    scale (s.mul a b) x = scale a (scale b x)
  sum : ∀ ⦃a b x⦄, V.mem a s.base → V.mem b s.base → V.mem x X →
    scale (s.add a b) x = plus (scale a x) (scale b x)
  dist : ∀ ⦃a x y⦄, V.mem a s.base → V.mem x X → V.mem y X →
    scale a (plus x y) = plus (scale a x) (scale a y)

namespace Space
variable (P : Space s)
theorem left (m : V.mem x P.X) : P.plus P.O x = x := (P.comm P.zero m).trans (P.right m)
theorem cancel (m : V.mem x P.X) (n : V.mem y P.X) (q : V.mem z P.X)
    (d : P.plus x y = P.plus x z) : y = z := by
  obtain ⟨t,g,w⟩ := P.inv m
  have u := congrArg (P.plus t) d
  rwa [←P.assoc g m n,←P.assoc g m q,P.comm g m,w,P.left n,P.left q] at u
theorem sz (h : V.mem a s.base) : P.scale a P.O = P.O := by
  have l := P.dist h P.zero P.zero
  rw [P.right P.zero] at l
  exact P.cancel (P.smul h P.zero) (P.smul h P.zero) P.zero
    (l.symm.trans (P.right (P.smul h P.zero)).symm)
theorem zs (h : V.mem x P.X) : P.scale s.z x = P.O := by
  have l := P.sum s.zero s.zero h
  rw [show s.add s.z s.z = s.z from (s.ok.2.2.2.2.2.1 _ s.zero).1] at l
  exact P.cancel (P.smul s.zero h) (P.smul s.zero h) P.zero
    (l.symm.trans (P.right (P.smul s.zero h)).symm)
theorem mix (a : V.mem x P.X) (b : V.mem y P.X) (c : V.mem z P.X) (d : V.mem w P.X) :
    P.plus (P.plus x y) (P.plus z w) = P.plus (P.plus x z) (P.plus y w) := by
  rw [P.assoc a b (P.add c d),←P.assoc b c d,P.comm b c,P.assoc c b d,P.assoc a c (P.add b d)]
end Space

end Interpolation
end Interval
end IU1636.Relative
