import ConjugationLines1636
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

structure Source (G : GroupCode V) where
  q : Point G
  w : Point G
  F : V.obj
  bad : (q*w*q⁻¹)*w ≠ w*(q*w*q⁻¹)

namespace Source
variable {G : GroupCode V} (s : Source G)

abbrev pivot := s.q * s.w
abbrev marked := s.w⁻¹ * s.q * s.w
abbrev effect := s.q * s.w * s.q⁻¹

theorem conjugate : s.pivot * s.w * s.pivot⁻¹ = s.effect := by
  simp [pivot,effect,mul_assoc]
theorem atP : s.pivot * s.w * s.pivot⁻¹ * s.pivot = s.pivot * s.w := by
  simp [mul_assoc]
theorem atQ : s.pivot * s.w * s.pivot⁻¹ * s.q = s.q * s.w := by
  rw [s.conjugate]
  simp [effect,mul_assoc]
theorem marked_ne : s.pivot * s.w * s.pivot⁻¹ * s.marked ≠ s.marked * s.w := by
  rw [s.conjugate]
  intro h
  apply s.bad
  have g : s.effect = s.marked * s.w * s.marked⁻¹ := by
    rw [←h]
    simp [mul_assoc]
  have e : s.marked * s.w * s.marked⁻¹ = s.w⁻¹ * s.effect * s.w := by
    simp [marked,effect,mul_assoc]
  exact (show s.effect*s.w = s.w*s.effect by
    calc
      s.effect * s.w = s.w * (s.w⁻¹ * s.effect * s.w) := by simp [mul_assoc]
      _ = s.w * s.effect := congrArg (s.w * ·) (g.trans e).symm)

abbrev active := Multiplication.active V s.F
abbrev pLine := Line.role s.active s.pivot
abbrev nLine := Line.role s.active s.pivot⁻¹
abbrev qLine := Line.role s.active s.q
abbrev rLine := Line.role s.active s.marked
abbrev wLine := Line.role (Multiplication.top V) s.w
abbrev dLine := Line.switch (Line.lower V s.F)
  (Line.switch (Multiplication.free V s.F) (Line.const s.w) (Line.const s.pivot)) (Line.const 1)
abbrev unitLine := Line.const (1 : Point G)

theorem control (i t : V.obj) : s.dLine.val i t =
    if (Line.lower V s.F).bit i t then
      (if (Multiplication.free V s.F).bit i t then s.w else s.pivot) else 1 := rfl

end Source

end Conjugation
end Interval
end IU1636.Relative
