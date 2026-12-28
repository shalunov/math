import IntervalSemi1636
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

namespace Multiplication
variable {μ ν : V.obj → V.obj → V.obj}

abbrev P₀ (V : ZFCModel.{0}) (a : V.obj) := hard V (π₀ V a)
abbrev Z₀ (V : ZFCModel.{0}) (a : V.obj) := soft V (π₀ V a)
abbrev Z₁ (V : ZFCModel.{0}) (a : V.obj) := arg V (π₀ V a)
abbrev W₀ (V : ZFCModel.{0}) (a : V.obj) := res V (π₀ V a)
abbrev U₀ (V : ZFCModel.{0}) (a : V.obj) := hard V (π₁ V a)
abbrev c₀ (V : ZFCModel.{0}) (a : V.obj) := soft V (π₁ V a)
abbrev c₁ (V : ZFCModel.{0}) (a : V.obj) := arg V (π₁ V a)
abbrev c₂ (V : ZFCModel.{0}) (a : V.obj) := res V (π₁ V a)

def tasks (V : ZFCModel.{0}) : TestsAt V where
  tuples H := eight V (obj V H)
  zero H x y := mul V H (P₀ V x) (c₀ V y) = Z₀ V x
  one H y z := mul V H (P₀ V z) (c₁ V y) = Z₁ V z ∧
    mul V H (c₀ V y) (W₀ V z) = mul V H (U₀ V z) (c₂ V y) ∧
    mul V H (c₁ V y) (W₀ V z) = mul V H (U₀ V z) (c₂ V y)
  test H x z d := mul V H (P₀ V x) (U₀ V d) = mul V H (P₀ V z) (U₀ V d) ∧
    ¬mul V H (Z₀ V x) (W₀ V d) = mul V H (Z₁ V z) (W₀ V d)
  dom := by
    intro _ _ _ h
    exact sqDF V (sqDF V (sqDF V (fieldDF V false h)))
  d0 := by
    intro _ _ _ _ _ h x y
    exact DP.eq ((fieldDF V true h).ev
      ((hardDF V (fieldDF V false x)).ordered (softDF V (fieldDF V true y)))) (softDF V (fieldDF V false x))
  d1 := by
    intro _ _ _ _ _ h y z
    have l := fieldDF V true h
    have a := fieldDF V true y
    have b := fieldDF V false z
    have k := l.ev ((hardDF V (fieldDF V true z)).ordered (resDF V a))
    exact (DP.eq (l.ev ((hardDF V b).ordered (argDF V a))) (argDF V b)).both
      ((DP.eq (l.ev ((softDF V a).ordered (resDF V b))) k).both
       (DP.eq (l.ev ((argDF V a).ordered (resDF V b))) k))
  d2 := by
    intro _ _ _ _ _ _ h x z d
    have l := fieldDF V true h
    have a := fieldDF V false x
    have b := fieldDF V false z
    have k := hardDF V (fieldDF V true d)
    have t := resDF V (fieldDF V false d)
    exact (DP.eq (l.ev ((hardDF V a).ordered k)) (l.ev ((hardDF V b).ordered k))).both
      (DP.eq (l.ev ((softDF V a).ordered t)) (l.ev ((argDF V b).ordered t))).neg

theorem excludes (h : Semi V H) : (tasks V).Excludes H := by
  intro x y z d a b c e r s t u
  change V.mem x (eight V (obj V H)) at a
  change V.mem y (eight V (obj V H)) at b
  change V.mem z (eight V (obj V H)) at c
  change V.mem d (eight V (obj V H)) at e
  simp only [tasks] at r s t u
  have assoc := @h.2.2
  apply u.2
  rw [←r,←s.1,assoc (first (first (first a))) (second (first (second b))) (second (second (first e))),
    assoc (first (first (first c))) (first (second (second b))) (second (second (first e))),
    t.2.1,t.2.2,
    ←assoc (first (first (first a))) (first (first (second e))) (second (second (second b))),
    ←assoc (first (first (first c))) (first (first (second e))) (second (second (second b))),u.1]

end Multiplication
end Interval
end IU1636.Relative
