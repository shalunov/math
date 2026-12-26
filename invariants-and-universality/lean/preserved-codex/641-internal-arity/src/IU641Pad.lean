import IU641Sets
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def mark (n : N M) := tri (S (S n))

def pulse (M : Model.{u}) (x : M.obj) (r : N M) :=
  ∃ n : N M, r = mark n ∨ (r = S (mark n) ∧ M.mem n.v x)

theorem mark_mono {a b : N M} (h : a ≤ b) : mark a ≤ mark b :=
  monoT (monoS (monoS h))

theorem mark_s (a : N M) : mark (S a) = plus a (S (S (S (mark a)))) := by
  change tri (S (S (S a))) = _
  rw [ts,comm,sp,sp,sp,ps,ps,ps]
  rfl

theorem mark_big (a : N M) : a ≤ mark a := ll (le_of_lt (next a)) (ll (le_of_lt (next _)) (leT _))

theorem pulse_empty {x : M.obj} {a i : N M} (l : S (mark a) < i) (h : i < mark (S a)) :
    ¬ pulse M x i := by
  rintro ⟨n,rfl|⟨rfl,_⟩⟩ <;> rcases total n a with e|e
  · exact nlt (ll (mark_mono e) (le_of_lt (next _))) l
  · exact nlt (mark_mono (Sle.mpr e)) h
  · exact nlt (monoS (mark_mono e)) l
  · exact nlt (ll (mark_mono (Sle.mpr e)) (le_of_lt (next _))) h

theorem mark_gap (a : N M) : S (mark a) < mark (S a) := by
  rw [mark_s]
  exact tll (trans (next _) (next _)) (leQ _ _)

theorem read_pulse (M : Model.{u}) (x : M.obj) (n : N M) :
    pulse M x (S (mark n)) ↔ M.mem n.v x := by
  constructor
  · rintro ⟨m,h⟩
    rcases total n m with (rfl|e)|e
    · exact (h.resolve_left (ne_of_lt (next _)).symm).2
    · have k := tll (mark_gap n) (mark_mono (Sle.mpr e))
      exact (ne_of_lt k (h.elim id (fun p => (ne_of_lt (trans k (next _)) p.1).elim))).elim
    · have k := tll (mark_gap m) (mark_mono (Sle.mpr e))
      exact h.elim (fun p => (ne_of_lt (trans (next _) (trans k (next _))) p.symm).elim)
        (fun p => (ne_of_lt (trans k (next _)) p.1.symm).elim)
  · exact fun h => ⟨n,.inr ⟨rfl,h⟩⟩

theorem no_shift {x y : M.obj} {a b : N M}
    (h : ∀ k, pulse M x (plus a k) ↔ pulse M y (plus b k)) : b ≤ a := by
  rcases total b a with e|e
  · exact e
  let k := S (S (S (mark b)))
  have u : pulse M y (plus b k) := ⟨S b,.inl (mark_s b).symm⟩
  have low : S (mark b) < plus a k := tll (trans (next _) (next _)) (leQ _ _)
  have high : plus a k < mark (S b) := by
    rw [mark_s,comm a,comm b]
    exact strictR _ e
  exact (pulse_empty low high ((h k).mpr u)).elim

theorem pulse_descend {x y : M.obj} {a b : N M}
    (h : ∀ k, pulse M x (plus a k) ↔ pulse M y (plus b k)) : E0 M x y := by
  have e := anti (no_shift h) (no_shift (fun k => (h k).symm))
  subst b
  refine ⟨a,?_⟩
  intro n hn
  let i := S (mark n)
  have k : a ≤ i := ll hn (ll (mark_big n) (le_of_lt (next _)))
  rcases split_sum a (S i) i (tll (next _) (leQ _ _)) with r|⟨m,_,hm⟩
  · exact (nlt k r).elim
  have f := h m
  rw [← hm] at f
  exact (read_pulse M x n).symm.trans (f.trans (read_pulse M y n))

end IU641.FO
