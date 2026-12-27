import CHOuter

/-! Distinct entire rows in either substitution case. When their
central prefixes agree, at least one spare digit differs from both
of the terminal values visible on the other side. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
open Decoration

theorem flip_metric {A : Type} (u v : List A) : fbar u v = fbar v u := by
  have h (x y : List A) : best x y ≤ best y x := by
    obtain ⟨M⟩ := attained x y
    exact le_best ⟨M.right,M.left,fun i => (M.letters i).symm⟩
  rw [fbar,fbar,add_comm u.length,le_antisymm (h u v) (h v u)]

theorem apart_flip {A : Type} {u v : List A} {q R : ℕ} {α : ℝ}
    (h : Replacement.Apart q R α u v) : Replacement.Apart q R α v u :=
  fun o t p b ho hp ht hb => (h p b o t hp ho hb ht).trans_eq (flip_metric _ _)

theorem local_flip {A : Type} {n c R : ℕ} {a : Angle} {α : ℝ}
    {X Y : Replacement.Input n a c} {x y : Fin (Twist.blocks n a.q*c) → A}
    (h : Replacement.Input.Local X Y x y R α) : Replacement.Input.Local Y X y x R α :=
  fun i j he => apart_flip (h j i he.symm)

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

def away (j k : B.Out) := ∀ d f, ¬B.F.grid.middle (B.block d) →
    B.select j d B.lastIx ≠ B.select k f B.lastIx

theorem away_test (j k : B.Out) (hne : j (Fin.last B.F.u) ≠ k (Fin.last B.F.u))
    (hd : j (Fin.last B.F.u) ≠ k (B.lastIx.castLE B.F.grid.wide)) : B.away j k := by
  intro d f hm
  by_cases hf : B.F.grid.middle (B.block f)
  · erw [select,select,B.F.grid.margin_visible _ hm,B.F.grid.central_visible _ hf]
    exact hd
  · erw [select,select,B.F.grid.margin_visible _ hm,B.F.grid.margin_visible _ hf]
    exact hne

theorem alternatives (j k : B.Out) (hne : j ≠ k) :
    (∃ i : B.Ix, j (i.castLE B.F.grid.wide) ≠ k (i.castLE B.F.grid.wide)) ∨
      B.away j k ∨ B.away k j := by
  by_cases h : ∃ i : B.Ix, j (i.castLE B.F.grid.wide) ≠ k (i.castLE B.F.grid.wide)
  · exact Or.inl h
  push Not at h
  have hh : j (Fin.last B.F.u) ≠ k (Fin.last B.F.u) := by
    intro he
    apply hne
    funext i
    by_cases hi : i.val < B.F.r+1
    · exact h ⟨i.val,hi⟩
    have hi' : i = Fin.last B.F.u := by
      apply Fin.ext
      rw [Fin.val_last]
      have := B.F.step
      omega
    rw [hi',he]
  refine Or.inr ?_
  by_cases hv : j (Fin.last B.F.u) = k (B.lastIx.castLE B.F.grid.wide)
  · exact Or.inr (B.away_test k j hh.symm (fun he => hh (hv.trans ((h _).symm.trans he.symm))))
  · exact Or.inl (B.away_test j k hh hv)

theorem rows_transfer {l R R' : ℕ} {α : ℝ}
    (j k : B.Out) (X Y : Replacement.Input n a B.c.val)
    (hR : 2 ≤ R) (hr : 2 ≤ R') (hL : 4*R' ≤ l) (hw : 40*R' ≤ B.F.grid.J)
    (hp : 64 ≤ B.F.grid.p)
    (ha : 0 < α) (ha' : α ≤ 1/8) (hloss : 1/(R:ℝ)+1/(R':ℝ) ≤ α/4) (hne : j ≠ k)
    (sep : ∀ i, Replacement.Input.Local X Y (B.readDigit j i) (B.readDigit k i) R α) :
    Replacement.Apart (B.k*l*a.q*a.q) R' (α/(8*B.F.grid.p))
      (twist n a B.c.val l X.w) (twist n a B.c.val l Y.w) := by
  rcases B.alternatives j k hne with ⟨i,hi⟩|h|h
  · have he := B.center_transfer j k i X Y hR (by omega) hL hw hp ha (by linarith) hi (sep i)
    have hp' : (64:ℝ) ≤ B.F.grid.p := by exact_mod_cast hp
    have hle : α/(8*B.F.grid.p) ≤ α/2 :=
      div_le_div_of_nonneg_left ha.le (by norm_num) (by linarith)
    intro o t p b hx hy ht hb
    exact hle.trans (le_trans (by linarith) (he o t p b hx hy ht hb))
  · exact B.margin_transfer j k _ X Y hR hr hL hw hp ha ha' hloss h (sep _)
  · exact apart_flip (B.margin_transfer k j _ Y X hR hr hL hw hp ha ha' hloss h (local_flip (sep _)))

end Bank

end ToralAbC.Nested.Channel
