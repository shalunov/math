import TGChart

/-! Two charts on the same inherited prefix. The terminal center
and margin coordinates pass through unchanged. Both charts occur on
the real scheduled grid and the choice respects reflection. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.TraceGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
variable (T : Trees) {n : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)

def mode {d : ℕ} (g : Fin d) : Bool :=
  decide (0 < g.val ∧ 0 < g.rev.val)

theorem mode_rev {d : ℕ} (g : Fin d) : mode g.rev = mode g := by
  simp only [mode,Fin.rev_rev,and_comm]

theorem mode_surj {d : ℕ} (h : 3 ≤ d) : Surjective (mode (d:=d)) := by
  intro b
  cases b with
  | false => exact ⟨⟨0,by omega⟩,by simp [mode]⟩
  | true =>
    refine ⟨⟨1,by omega⟩,?_⟩
    simp only [mode,decide_eq_true_eq,Fin.val_rev]
    omega

def group (c : B.Cell) := (B.address.symm c).2.1
def switch (c : B.Cell) := mode (group B c)

theorem switch_toggle (c : B.Cell) (b : ZMod 2) : switch B (toggle b c) = switch B c := by
  rcases binary b with rfl|rfl
  · rw [toggle_zero]
  rw [toggle_one]
  obtain ⟨⟨d,g,v,x,y⟩,rfl⟩ := B.address.surjective c
  have he : (B.address (d,g,v,x,y)).rev = B.address (d.rev,g.rev,v.rev,x.rev,y.rev) := by
    change (finProdFinEquiv (d,finProdFinEquiv (g,
      finProdFinEquiv (v,finProdFinEquiv (x,y))))).rev = _
    erw [rev_pair,rev_pair,rev_pair,rev_pair]
    rfl
  rw [he,switch,switch,group,group,symm_apply_apply,symm_apply_apply,mode_rev]

theorem group_cell (d : Fin (Twist.blocks n a.q)) (g : Fin B.F.groups.val) (v : B.F.Block)
    (xy : Fin s.val × Fin s.val) : group B (B.cell d g v xy) = g := by
  rw [group,Channel.Bank.cell,symm_apply_apply]

theorem switch_surj (h : 3 ≤ B.F.groups.val) : Surjective (switch B) := by
  intro b
  obtain ⟨g,hg⟩ := mode_surj h b
  refine ⟨B.cell ⟨0,Stage.blocks_pos⟩ g B.F.grid.firstBlock (⟨0,s.property⟩,⟨0,s.property⟩),?_⟩
  rw [switch,group_cell,hg]

def useChart (b : Bool) (j : B.Out) : B.Out := fun i =>
  if b = true ∧ i.val < B.F.r then chart T n (B.F.u+1) j i else j i

def atMode (b : Bool) (n d : ℕ) : Perm (Code (n+1) d) :=
  if b then chart T n d else Equiv.refl _

theorem use_prefix {t : ℕ} (ht : t ≤ B.F.r) (b : Bool) (j : B.Out) :
    trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) (useChart T B b j) =
      atMode T b n t (trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) j) := by
  let h := (ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide
  cases b with
  | false =>
    have hx : useChart T B false j = j := by
      funext i
      simp [useChart]
    rw [hx]
    rfl
  | true =>
    refine Eq.trans ?_ (chart_trim T h j)
    funext i
    exact ite_eq_left ⟨rfl,i.isLt.trans_le ht⟩

theorem use_chart_action {t : ℕ} {g : Branch.Vector} (ht : t+1 ≤ B.F.r)
    (hg : present T n t g) (j k : B.Out)
    (h : trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) k =
      act T (n+1) (t+1) g (trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) j))
    (b : Bool) :
    trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) (useChart T B b k) =
      act T (n+1) (t+1) g
        (trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) (useChart T B b j)) := by
  rw [use_prefix T B ht,use_prefix T B ht,h]
  cases b with
  | false => rfl
  | true => exact chart_move T _ hg

end ToralAbC.Nested.TraceGauge
