import DGInstruction

/-! Recover both tested high keys from a signed comparison of the
actual aligned columns. Only equality of old high digits is needed. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge

theorem scale_readback {s N : ℕ} (hs : 2 ≤ s) (r q : Fin N) (a b : ZMod 2)
    (h : ∀ z : Fin (span s N 1),
      pattern r (toggle a z) = pattern q (toggle b z)) : r = q := by
  by_contra hn
  have hp : 0 < span s N 1 := by unfold span; positivity
  let : NeZero (span s N 1) := ⟨hp.ne'⟩
  obtain ⟨z,hz⟩ := (joint (s:=s) (T:=1) hn).surj
    ((toggle a).symm ⟨0,by omega⟩,(toggle b).symm ⟨1,hs⟩)
  have hh := h z
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hz
  have ha : pattern r (toggle a z) = toggle a (pattern r z) := order_pattern _ _ _
  have hb : pattern q (toggle b z) = toggle b (pattern q z) := order_pattern _ _ _
  rw [ha,hb,h₁,h₂,apply_symm_apply,apply_symm_apply] at hh
  exact Nat.zero_ne_one (congrArg Fin.val hh)

variable (T : Trees) {n : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)
variable {t : ℕ}

def agrees (ht : t+1 ≤ B.F.r) (j k : B.Out) (b : ZMod 2) :=
  ∀ z : B.Col, ∀ i : Fin (t+1),
    B.topAt (i.castLE (ht.trans (Nat.le_succ _))) (stream T B j z) =
    B.topAt (i.castLE (ht.trans (Nat.le_succ _))) (stream T B k (toggle b z))

theorem id_equal (ht : t+1 ≤ B.F.r) (j k : B.Out) (b : ZMod 2)
    (h : agrees T B ht j k b) (c : B.Cell) (i : Fin (t+1)) :
    let r : B.Ix := i.castLE (ht.trans (Nat.le_succ _))
    B.idAt (useChart T B (switch B c) j) c r =
      B.idAt (useChart T B (switch B c) k) (toggle b c) r := by
  let x := useChart T B (switch B c) j
  let y := useChart T B (switch B c) k
  let r : B.Ix := i.castLE (ht.trans (Nat.le_succ _))
  let d := toggle b c
  have hm (z : B.Time) : B.axis x c r z = B.axis y d r (toggle b z) := by
    have hh := h (finProdFinEquiv (c,z)) i
    have hp : toggle b (finProdFinEquiv (c,z)) =
        finProdFinEquiv (toggle b c,toggle b z) := order_pair _ _ _
    rw [hp,at_cell,at_cell,switch_toggle] at hh
    rw [Channel.Bank.topAt,Channel.Bank.topAt,B.field,B.field] at hh
    exact Fin.ext hh
  have hn : B.idAt x c r = B.idAt y d r := by
    apply scale_readback ((by decide : 2 ≤ 4096).trans (big n)) (B.idAt x c r) (B.idAt y d r)
      (B.flipAt r (B.select x c r)) (B.flipAt r (B.select y d r)+b)
    intro z
    rw [toggle_add]
    exact hm z
  exact hn

theorem cell_key (ht : t+1 ≤ B.F.r) (j k : B.Out) (b : ZMod 2)
    (h : agrees T B ht j k b) (c : B.Cell) (i : Fin (t+1)) :
    let h' := (ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide
    key (trim h' (useChart T B (switch B c) j) i) =
      key (trim h' (useChart T B (switch B c) k) i) := by
  let r : B.Ix := i.castLE (ht.trans (Nat.le_succ _))
  have hn := id_equal T B ht j k b h c i
  have he := (B.id_fields hn).2.1
  have hi : r.val < B.F.r := i.isLt.trans_le ht
  rw [B.selected_inherited _ _ _ hi,B.selected_inherited _ _ _ hi] at he
  exact he

theorem resolve (ht : t+1 ≤ B.F.r) (ht' : t ≤ n+1) (hw : 3 ≤ B.F.groups.val)
    (j k : B.Out) (b : ZMod 2) (h : agrees T B ht j k b) :
    let h' := (ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide
    ∃ g, present T n t g ∧ trim h' k = act T (n+1) (t+1) g (trim h' j) := by
  intro h'
  apply (chart_test T ht' _ _).mp
  have hv (u : Bool) (i : Fin (t+1)) :
      key (atMode T u n (t+1) (trim h' j) i) =
      key (atMode T u n (t+1) (trim h' k) i) := by
    obtain ⟨c,rfl⟩ := switch_surj B hw u
    rw [← use_prefix T B ht,← use_prefix T B ht]
    exact cell_key T B ht j k b h c i
  exact ⟨hv false,hv true (Fin.last t)⟩

end ToralAbC.Nested.DualGauge
