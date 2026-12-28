import ConjugationSource1636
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

namespace Source
variable {G : GroupCode V} (s : Source G)

theorem first_task (ij : V.mem i j) (f : ¬ V.atPair s.F i j) (t : V.obj) :
    s.pLine.val i t * s.dLine.val j t = s.dLine.val j t * s.pLine.val i t := by
  rw [Line.role_at,s.control]
  by_cases a : s.active.bit i t
  · have e : ¬(Multiplication.free V s.F).bit j t := fun z => z ⟨i,a,ij,f⟩
    rw [ite_eq_left a]
    split
    · rfl
    simp
  rw [ite_eq_right a]
  simp

theorem second_task (ij : V.mem i j) (f : V.atPair s.F i j) (t : V.obj) :
    s.qLine.val j t * s.dLine.val i t = s.dLine.val i t * s.rLine.val j t := by
  rw [Line.role_at,Line.role_at,s.control]
  by_cases a : s.active.bit j t
  · have e : (Line.lower V s.F).bit i t := ⟨j,a,ij,f⟩
    rw [ite_eq_left a,ite_eq_left a,ite_eq_left e]
    split <;> simp [pivot,marked,mul_assoc]
  rw [ite_eq_right a,ite_eq_right a]
  simp

theorem third_task (hj : V.mem j V.omegaTwo) (ij : V.mem i j) (f : V.atPair s.F i j) (t : V.obj) :
    s.wLine.val j t * s.dLine.val i t = s.dLine.val i t * s.wLine.val j t := by
  rw [Line.role_at,s.control]
  by_cases a : (Multiplication.top V).bit j t
  · rw [ite_eq_left a]
    change j = π₀ V t at a
    subst j
    split
    · rename_i h
      rw [ite_eq_left (show (Multiplication.free V s.F).bit i t from
        fun l => incompatible hj l h ⟨ij,f⟩)]
    simp
  rw [ite_eq_right a]
  simp

end Source
end Conjugation
end Interval
end IU1636.Relative
