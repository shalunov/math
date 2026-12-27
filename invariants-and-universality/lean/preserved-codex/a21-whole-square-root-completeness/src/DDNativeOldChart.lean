import DDNativeLimitDecode
set_option warningAsError true
open ToralAbC Set MeasureTheory Filter
open scoped ENNReal Topology Classical
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration Variable ToralAbC.Nested.Descent.Shift

theorem oldChart_next_chart_core (T : Trees) (e : Tolerances) (n c : ℕ)
    (z : ((entryAt T e n).instruction.grid e).Box) (u v : ℝ)
    (hu : ((entryAt T e n).instruction.grid e).inner u)
    (hv : ((entryAt T e n).instruction.grid e).inner v) :
    let G := (entryAt T e n).instruction.grid e
    let q := (angleAt T e n).q
    let z' := (entryAt T e n).instruction.perm (cut (bits T) (n+1)) z
    let col := c+Twist.offset n q (z.1.val / (entryAt T e n).c.val)
    physicalChart T e n (((phaseAt T e (n+1)).H (cut (bits T) (n+1))).torus
        (πT (shift ((c:ℝ)/q) (G.point z u v)))) =
      πT (shift ((col : ℝ)/q) (G.point z' u v)) := by
  intro G q z' col
  rw [phase_next_H,lift_torus_comp]
  have hc := (((alternate T).kernels e n (cut (bits T) (n+1))).1.2 c z u v hu hv)
  change (((route T e).step e n).h (cut (bits T) (n+1))).torus
    (πT (shift ((c : ℝ)/q) (G.point z u v))) =
      πT (shift (((c : ℝ)+Twist.offset n q (z.1.val/(entryAt T e n).c.val))/q) (G.point z' u v)) at hc
  rw [hc,← Nat.cast_add]
  exact ((phaseAt T e n).H (cut (bits T) n)).torus.symm_apply_apply _

#print axioms oldChart_next_chart_core
end ToralAbC.Nested.DualGauge.Native
