import InterpolationGenerated1636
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
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}

def line (s : Scalars V) : Space s where
  X := s.base
  O := s.z
  plus := Nil.op V s.A
  scale := Nil.op V s.B
  dp := Nil.opDF V s.A
  ds := Nil.opDF V s.B
  zero := s.zero
  add := (Nil.represents s.ok.1).closed
  smul := (Nil.represents s.ok.2.1).closed
  assoc := by
    intro x y z a b c
    have p := Nil.represents s.ok.1
    rw [←p.same a b,←p.same b c,←p.same (s.plus a b) c,←p.same a (s.plus b c)]
    exact (s.ok.2.2.2.2.2.2.2 _ _ _ a b c).1
  comm := by
    intro x y a b
    have p := Nil.represents s.ok.1
    exact (p.same a b).symm.trans ((s.ok.2.2.2.2.2.2.1 _ _ a b).1.trans (p.same b a))
  right := fun _ a => ((Nil.represents s.ok.1).same a s.zero).symm.trans (s.ok.2.2.2.2.2.1 _ a).1
  inv := by
    intro x a
    obtain ⟨y,b,e⟩ := s.neg a
    exact ⟨y,b,((Nil.represents s.ok.1).same a b).symm.trans e⟩
  unit := by
    intro x a
    exact ((Nil.represents s.ok.2.1).same s.one a).symm.trans
      ((s.ok.2.2.2.2.2.2.1 _ _ s.one a).2.trans (s.ok.2.2.2.2.2.1 _ a).2.1)
  prod := by
    intro x y z a b c
    have p := Nil.represents s.ok.2.1
    rw [←p.same b c,←p.same (s.times a b) c,←p.same a (s.times b c)]
    exact (s.ok.2.2.2.2.2.2.2 _ _ _ a b c).2.1
  sum := by
    intro x y z a b c
    have p := Nil.represents s.ok.1
    have r := Nil.represents s.ok.2.1
    rw [←r.same (s.plus a b) c,←r.same a c,←r.same b c,←p.same (s.times a c) (s.times b c),
      (s.ok.2.2.2.2.2.2.1 _ _ (s.plus a b) c).2,Scalars.mul,(s.ok.2.2.2.2.2.2.1 _ _ a c).2,
      (s.ok.2.2.2.2.2.2.1 _ _ b c).2]
    exact (s.ok.2.2.2.2.2.2.2 _ _ _ c a b).2.2
  dist := by
    intro x y z a b c
    have p := Nil.represents s.ok.1
    have r := Nil.represents s.ok.2.1
    rw [←p.same b c,←r.same a (s.plus b c),←r.same a b,←r.same a c,←p.same (s.times a b) (s.times a c)]
    exact (s.ok.2.2.2.2.2.2.2 _ _ _ a b c).2.2

theorem line_add (a : V.mem x s.base) (b : V.mem y s.base) :
    (line s).plus x y = s.add x y := ((Nil.represents s.ok.1).same a b).symm

theorem line_scale (a : V.mem x s.base) (b : V.mem y s.base) :
    (line s).scale x y = s.mul x y := ((Nil.represents s.ok.2.1).same a b).symm

end Interpolation
end Interval
end IU1636.Relative
