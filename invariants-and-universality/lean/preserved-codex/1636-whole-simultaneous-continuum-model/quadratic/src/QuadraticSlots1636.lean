import QuadraticEvaluation1636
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
namespace Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}

namespace Free
variable (R' : Free P)
def slot (i j : V.obj) := R'.D.idx.out (V.ordered i j)
theorem slotDF : Binary V R'.slot := fun x y => R'.D.idx.outDF (x.ordered y)
theorem slot_mem (a : V.mem i V.omega) (b : V.mem j V.omega) : V.mem (R'.slot i j) R'.D.idx.I :=
  R'.D.idx.last (pair_mem a b)
theorem slot_eq (a : V.mem i V.omega) (b : V.mem j V.omega)
    (c : V.mem k V.omega) (d : V.mem l V.omega) :
    R'.slot i j = R'.slot k l ↔ i = k ∧ j = l := by
  refine ⟨fun h => ordered_inj (M:=V) (R'.D.idx.out_inj (pair_mem a b) (pair_mem c d) h),?_⟩
  rintro ⟨rfl,rfl⟩
  rfl

def wt (i j z y : V.obj) (Q : Space s) := Q.scale (V.ev z (R'.slot i j)) y
theorem wt_linear (a : V.mem i V.omega) (b : V.mem j V.omega) (c : V.mem y Q.X) :
    Linear P Q (fun z => R'.wt i j z y Q) :=
  scalar_linear R'.D.basis (R'.slot_mem a b) c

theorem wt_gen (a : V.mem i V.omega) (b : V.mem j V.omega) (c : V.mem y Q.X)
    (e : V.mem k V.omega) : R'.wt i j (R'.D.gen k) y Q = Q.O := by
  have n : R'.slot i j ≠ R'.D.idx.lin k := fun p => R'.D.idx.diff e (pair_mem a b) p.symm
  exact (scalar_at R'.D.basis (R'.D.idx.first e) (R'.slot_mem a b) c).trans (ite_eq_right n)

theorem wt_out (a : V.mem i V.omega) (b : V.mem j V.omega) (c : V.mem y Q.X)
    (d : V.mem k V.omega) (e : V.mem l V.omega) :
    R'.wt i j (R'.D.val (V.ordered k l)) y Q = if i = k ∧ j = l then y else Q.O := by
  exact (scalar_at R'.D.basis (R'.slot_mem d e) (R'.slot_mem a b) c).trans
    (if_congr (R'.slot_eq a b d e) rfl rfl)

def pulse (Q : Space s) (i x j : V.obj) := if i = j then x else Q.O
theorem pulseDF (Q : Space s) (i x : V.obj) : InternalFn V (pulse Q i x) :=
  fun a => branch (DP.eq (DF.const _ _) a.up) (DF.const _ _) (DF.const _ _)

theorem pulse_mem (a : V.mem x Q.X) (i j : V.obj) : V.mem (pulse Q i x j) Q.X := by
  unfold pulse
  split
  · exact a
  exact Q.zero

theorem mul_pulse (d : TripleFree Q γ) (a : V.mem x Q.X) (b : V.mem y Q.X) (i j k l : V.obj) :
    γ (pulse Q i x k) (pulse Q j y l) = if i = k ∧ j = l then γ x y else Q.O := by
  unfold pulse
  by_cases n : i = k
  · rw [ite_eq_left n]
    by_cases h : j = l
    · rw [ite_eq_left h,ite_eq_left (And.intro n h)]
    rw [ite_eq_right h,ite_eq_right (show ¬(i = k ∧ j = l) from fun z => h z.2)]
    exact (d.right a).zero
  rw [ite_eq_right n,ite_eq_right (show ¬(i = k ∧ j = l) from fun z => n z.1)]
  exact (d.left (pulse_mem b j l)).zero
end Free

end Quadratic
end Interval
end IU1636.Relative
