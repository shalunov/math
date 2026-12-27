import DDChart

/-! Prediction from a different cell forces the opposite sign.
It also singles out a pair of actual clock positions from that crop. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Descent.Dual
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open DualGauge
variable (T : Trees) {n t : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)

theorem cell_read {j k : B.Out} {P : B.Col → B.Col → Prop}
    (ht : t+1 ≤ B.F.r) {g : Branch.Vector} (hg : present T n t g)
    (he : trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) k =
      act T (n+1) (t+1) g (trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) j))
    (h : evidence T B ht j k P) :
    parity g = 1 ∧ ∃ c : B.Cell, ∃ x y : B.Time,
      P (finProdFinEquiv (c,x)) (finProdFinEquiv (c.rev,y)) := by
  obtain ⟨c,hc⟩ := h.2.2
  obtain ⟨x,d,y,⟨hn,hp⟩,hid⟩ := recover_rank B hc
  have hne : c ≠ d := by
    have hd (u : B.Cell) (z : B.Time) : (finProdFinEquiv (u,z)).divNat = u :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (u,z))
    rw [hd,hd] at hn
    exact hn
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
  rcases binary (parity g) with h₀|h₁
  · rw [h₀,toggle_zero] at hf
    exact False.elim (hne hf)
  · rw [h₁,toggle_one] at hf
    have hr : c.rev = d := by rw [hf,Fin.rev_rev]
    exact ⟨h₁,c,x,y,by rw [hr]; exact hp⟩

theorem reverse_readback (ht : t+1 ≤ B.F.r) (hn : t ≤ n+1)
    {j k : B.Out} {P : B.Col → B.Col → Prop} (h : evidence T B ht j k P) :
    agrees T B ht j k 1 ∧ ∃ c : B.Cell, ∃ x y : B.Time,
      P (finProdFinEquiv (c,x)) (finProdFinEquiv (c.rev,y)) := by
  obtain ⟨g,hg,he⟩ := obtain_action T B ht hn h
  obtain ⟨hp,hm⟩ := cell_read T B ht hg he h
  have ha := agree_of_action T B ht hg j k he
  rw [hp] at ha
  exact ⟨ha,hm⟩

end ToralAbC.Nested.Descent.Dual
