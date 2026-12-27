import TGChart

/-! Two charts on the same inherited prefix. The terminal center
and margin coordinates pass through unchanged. Both charts occur on
the real scheduled grid and the choice respects reflection. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge


/- Equal access to both tests. The middle half uses translated keys
and the two outer quarters use raw keys. Reflection preserves the mode. -/
def mode {d : ℕ} (g : Fin d) : Bool :=
  decide ((d+1)/4 ≤ g.val ∧ (d+1)/4 ≤ g.rev.val)

theorem mode_rev {d : ℕ} (g : Fin d) : mode g.rev = mode g := by
  simp only [mode,Fin.rev_rev,and_comm]

def sampleGroup {d : ℕ} (_h : 3 ≤ d) (b : Bool) (i : Fin ((d+1)/4)) : Fin d :=
  ⟨i.val + if b then (d+1)/4 else 0,by split <;> omega⟩

theorem sample_mode {d : ℕ} (h : 3 ≤ d) (b : Bool) (i : Fin ((d+1)/4)) :
    mode (sampleGroup h b i) = b := by
  cases b
  · apply decide_eq_false_iff_not.mpr
    intro hh
    have hv := hh.1
    simp [sampleGroup] at hv
    omega
  · apply decide_eq_true_eq.mpr
    rw [Fin.val_rev]
    simp [sampleGroup]
    omega

theorem sample_injective {d : ℕ} (h : 3 ≤ d) (b : Bool) :
    Injective (sampleGroup h b) := by
  intro i j e
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))

theorem mode_surj {d : ℕ} (h : 3 ≤ d) : Surjective (mode (d:=d)) :=
  fun b => ⟨_,sample_mode h b ⟨0,by omega⟩⟩

theorem mode_mass {d : ℕ} (h : 3 ≤ d) (b : Bool) :
    d ≤ 6*(Finset.univ.filter fun g : Fin d => mode g = b).card := by
  have he : (Finset.univ : Finset (Fin ((d+1)/4))).card ≤
      (Finset.univ.filter fun g : Fin d => mode g = b).card := by
    apply Finset.card_le_card_of_injOn (sampleGroup h b)
    · exact fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,sample_mode h b i⟩
    exact (sample_injective h b).injOn
  rw [Finset.card_univ,Fintype.card_fin] at he
  omega

variable (T : Trees) {n : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)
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

end ToralAbC.Nested.DualGauge
