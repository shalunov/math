import DGNativePredictor
import CHMargins
namespace ToralAbC.Nested.DualGauge
open Equiv Function Finset
open scoped Classical
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration
noncomputable section

private theorem frame_central_clock {n : Nat} {a : Angle} {s : Pos}
    (B : Bank n a s) (x : B.Col) :
    Window.central B.F.grid.p B.F.grid.J B.k x.val ↔
      Channel.interior (B.edgeLen 1) (B.period 1) x.val := by
  have hx : B.clock 1 x.val=x.divNat := by
    apply Fin.ext
    change x.val / (B.L*1) % B.cells = x.val/B.L
    rw [Nat.mul_one,Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul B.Lpos).mpr x.isLt)]
  have hj : finProdFinEquiv (x.divNat,x.modNat)=x := finProdFinEquiv.apply_symm_apply x
  have hm : B.F.grid.middle (B.block x.divNat) ↔
      Channel.interior (B.edgeLen 1) (B.period 1) x.val := by
    simpa only [hx] using B.middle_clock (by decide : 0 < 1) x.val
  simpa only [hj] using (B.window x.divNat x.modNat).trans hm

theorem central_complement_card {n : Nat} {a : Angle} {s : Pos} (B : Bank n a s) :
    B.F.grid.p *
      (Finset.univ.filter fun x : B.Col => ¬ Window.central B.F.grid.p B.F.grid.J B.k x.val).card
      ≤ 2*(B.cells*B.L) := by
  classical
  have he : (Finset.univ.filter fun x : B.Col => ¬ Window.central B.F.grid.p B.F.grid.J B.k x.val) =
      Channel.edges (B.edgeLen 1) (B.period 1) 0 (B.cells*B.L) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Channel.edges,Nat.zero_add]
    exact not_congr (frame_central_clock B x)
  rw [he]
  have hp : 0 < B.period 1 := Nat.mul_pos B.npos (B.unitLen_pos (by decide))
  have hk : 2 ≤ Twist.blocks n a.q := by
    rw [Twist.blocks_eq]
    have h : 0 < Twist.M n a.q := Nat.mul_pos (Nat.pow_pos (by decide)) a.pos
    omega
  have hlarge : 2*B.period 1 ≤ B.cells*B.L := by
    have hProd : B.cells*B.L = (Twist.blocks n a.q * B.F.groups.val)*B.period 1 := by
      simp only [Bank.cells,Bank.strip,Bank.period,Bank.unitLen,Nat.mul_one]
      ac_rfl
    rw [hProd]
    apply Nat.mul_le_mul_right
    exact hk.trans (Nat.le_mul_of_pos_right _ B.F.groups.property)
  exact Channel.edge_fraction hp (B.period_eq 1) hlarge 0

theorem actual_central_complement_card (T : Trees) (e : Tolerances) (n : Nat) :
    Scale.p (n+1) *
      (Finset.univ.filter fun x : Sites T e n =>
        ¬ Window.central (Scale.p (n+1)) (actual T e n).F.grid.J (actual T e n).k x.val).card
      ≤ 2*((actual T e n).cells*(actual T e n).L) := by
  exact central_complement_card (actual T e n)

end
end ToralAbC.Nested.DualGauge
