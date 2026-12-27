import DDReadOrigin

/-! The row action has odd parity independently of which two cells
contain the origin. Apply the rank test to those cells themselves to
force their relative orientation, even in the diagonal case. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Descent.Dual
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge

variable (T : Trees) {n t : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)

theorem matched {j k : B.Out} {c d : B.Cell} (ht : t+1 ≤ B.F.r)
    {g : Branch.Vector} (hg : present T n t g) (hp : parity g = 1)
    (he : trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) k =
      act T (n+1) (t+1) g (trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) j))
    (h : localScore T B j k c ((Fin.last t).castLE (ht.trans (Nat.le_succ _)))
      (fun _ y => y.divNat = d)) : c.rev = d := by
  obtain ⟨_,w,y,hd,hid⟩ := recover_rank B h
  have hw : w = d :=
    (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (w,y))).symm.trans hd
  subst w
  have hs := same_switch B hid
  unfold tagged at hid
  rw [hs] at hid
  let i := Fin.last t
  let r : B.Ix := i.castLE (ht.trans (Nat.le_succ B.F.r))
  let u := useChart T B (switch B c) j
  let v := useChart T B (switch B c) k
  have hi : r.val < B.F.r := i.isLt.trans_le ht
  have hm : B.select v d r = B.select u c r + sample T (n+1) g := by
    rw [B.selected_inherited _ _ _ hi,B.selected_inherited _ _ _ hi,← rho_same hg]
    exact congrFun (use_chart_action T B ht hg j k he (switch B c)) i
  have hl : toggle (B.flipAt r (B.select u c r)) c =
      toggle (B.flipAt r (B.select v d r)) d := (B.id_fields hid).2.2
  rw [Channel.Bank.flipAt,Channel.Bank.flipAt,ite_eq_left hi,ite_eq_left hi,hm,
    sign_shift _ hg,toggle_add] at hl
  have hf : c = toggle (parity g) d := (toggle _).injective hl
  rw [hf,hp,toggle_one,Fin.rev_rev]

end ToralAbC.Nested.Descent.Dual
