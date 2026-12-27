import DDReserve

/-! Decode the two cells which actually contain the orbit origin,
without requiring their central portions to cover a fixed fraction. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances) {n t : ℕ}

def nearOrigin (x : Tape Letter) (j : Row T (n+1)) (c : Fin (number T e n)) :=
  ∃ u : ℤ, sheltered u (widthAt T e n) (ticksAt T e n) (guardTicks T e n) ∧
    runAt x u (widthAt T e n) (copiesAt T e n) (cellWord T e j c)

set_option maxHeartbeats 1600000 in
theorem score_at_origin {δ : ℝ} {x y : Tape Letter} {C : Code Letter}
    (hd : 0 < δ) (hu : unambiguous T e t δ)
    (hn : max 2 (born T (t+1)) ≤ n) (h : t+1 ≤ Variable.rank T n)
    (hs : short C (widthAt T e n)) (hf : forecasts C x y (δ/1152))
    (j k : Row T (n+1)) (c d : Fin (number T e n))
    (hx : nearOrigin T e x j c) (hy : nearOrigin T e y k d) :
    Dual.localScore T (DualGauge.actual T e n) (code T (n+1) j) (code T (n+1) k)
      c ((Fin.last t).castLE (h.trans (Nat.le_succ _))) (fun _ b => b.divNat = d) := by
  obtain ⟨u,h₁,hx⟩ := hx
  obtain ⟨v,h₂,hy⟩ := hy
  let q := widthAt T e n
  let K := pivot q u v
  have hq : 0 < q := (DualGauge.angleAt T e n).pos
  obtain ⟨E,hE,hL,hg⟩ := band_keep (N:=slots T e n) (l:=copiesAt T e n) hq hd
    (guard_size T e n) (guard_pos T e n) h₁ h₂ hf
  have hl : 0 < copiesAt T e n := by have := enough_copies T e n; omega
  apply score_of_hits T e (C:=C) (δ:=δ) (K:=K) h (Fin.last t) j k c d _
    hl (above_chance T e n E.card hL)
  · exact fun _ ha => (Finset.mem_filter.mp (hE ha)).1
  · intro a _
    exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (d,_))
  intro a ha
  have hw (r : Row T (n+1)) (s : Fin (number T e n))
      (b : Fin (slots T e n)) : (wordAt T e r s b).length = q := size_twisted T e n _
  obtain ⟨ha₁,ha₂⟩ := core_reads hq hs (hw j c) (hw k d)
    (reindex_run T e hx) (reindex_run T e hy) (hE ha)
  exact row_hit T e hu hn h (Fin.last t) (child T e j c a)
    (child T e k d (reflectTick K a)) ha₁ ha₂ (hg a ha)

end ToralAbC.Nested.Descent.Shift.Paired
