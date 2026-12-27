import ADRecovery
import DGSigned

/-! A rank recovered from a successful crop identifies the chart even
when the target's cell and fine time were not known in advance. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Descent.Dual
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open DualGauge
variable (T : Trees) {n t : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)

def tagged (j : B.Out) (c : B.Cell) := useChart T B (switch B c) j

def localScore (j k : B.Out) (c : B.Cell) (i : B.Ix)
    (P : B.Col → B.Col → Prop) :=
  Score B (tagged T B j c) c (tagged T B k) i
    (fun x d y => P (finProdFinEquiv (c,x)) (finProdFinEquiv (d,y)))

theorem same_switch {j k : B.Out} {c d : B.Cell} {i : B.Ix}
    (h : B.idAt j c i = B.idAt k d i) : switch B d = switch B c := by
  have hh := congrArg (switch B) (B.id_fields h).2.2
  rw [switch_toggle,switch_toggle] at hh
  exact hh.symm

theorem key_from_score (ht : t+1 ≤ B.F.r) {j k : B.Out} {c : B.Cell}
    {i : Fin (t+1)} {P : B.Col → B.Col → Prop}
    (h : localScore T B j k c (i.castLE (ht.trans (Nat.le_succ _))) P) :
    let h' := (ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide
    key (atMode T (switch B c) n (t+1) (trim h' j) i) =
      key (atMode T (switch B c) n (t+1) (trim h' k) i) := by
  intro h'
  rw [← use_prefix T B ht,← use_prefix T B ht]
  obtain ⟨_,d,_,_,he⟩ := recover_rank B h
  have hm := same_switch B he
  unfold tagged at he
  rw [hm] at he
  have hk := (B.id_fields he).2.1
  have hi : (i.castLE (ht.trans (Nat.le_succ B.F.r))).val < B.F.r := i.isLt.trans_le ht
  rw [B.selected_inherited _ _ _ hi,B.selected_inherited _ _ _ hi] at hk
  exact hk

def evidence (ht : t+1 ≤ B.F.r) (j k : B.Out) (P : B.Col → B.Col → Prop) :=
  (∀ i : Fin (t+1), ∃ c : B.Cell, switch B c = false ∧
    localScore T B j k c (i.castLE (ht.trans (Nat.le_succ _))) (fun _ _ => True)) ∧
  (∃ c : B.Cell, switch B c = true ∧
    localScore T B j k c ((Fin.last t).castLE (ht.trans (Nat.le_succ _))) (fun _ _ => True)) ∧
  ∃ c : B.Cell, localScore T B j k c ((Fin.last t).castLE (ht.trans (Nat.le_succ _)))
    (fun x y => x.divNat ≠ y.divNat ∧ P x y)

theorem obtain_action (ht : t+1 ≤ B.F.r) (hn : t ≤ n+1)
    {j k : B.Out} {P : B.Col → B.Col → Prop} (h : evidence T B ht j k P) :
    let h' := (ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide
    ∃ g, present T n t g ∧ trim h' k = act T (n+1) (t+1) g (trim h' j) := by
  intro h'
  apply (TraceGauge.chart_test T hn _ _).mp
  constructor
  · intro i
    obtain ⟨c,hc,hx⟩ := h.1 i
    have hh := key_from_score T B ht (i:=i) hx
    rw [hc] at hh
    exact hh
  · obtain ⟨c,hc,hx⟩ := h.2.1
    have hh := key_from_score T B ht (i:=Fin.last t) hx
    rw [hc] at hh
    exact hh

end ToralAbC.Nested.Descent.Dual
