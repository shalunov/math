import IULevel

namespace InvariantsUniversality.ShaniFilter

variable {n k : ℕ}

theorem ok_take (h : k ≤ n) {p : P n} (hp : OK n p) :
    OK k (fun i => p (i.castLE h)) := by
  induction h with
  | refl => exact hp
  | step _ ih => exact ih (p := fun i => p i.castSucc) (valid_ok hp)

def trunc (hk : k ≤ n + 1) (z : {z : P n × Mat // Valid n z.1 z.2}) : Level k :=
  ⟨_, ok_take hk (p := Fin.snoc (α := fun _ => Mat) z.val.1 z.val.2)
    (by simpa only [OK, Fin.snoc_last, Fin.snoc_castSucc] using z.property)⟩

theorem continuous_trunc (hk : k ≤ n + 1) : Continuous (trunc hk) := by
  unfold trunc
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  generalize i.castLE hk = j
  cases j using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact continuous_subtype_val.snd
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp continuous_subtype_val.fst

theorem measurable_trunc (hk : k ≤ n + 1) : Measurable (trunc hk) := by
  unfold trunc
  refine Measurable.subtype_mk (.of_eval fun i => ?_)
  generalize i.castLE hk = j
  cases j using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact measurable_subtype_coe.snd
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_subtype_coe.fst

end InvariantsUniversality.ShaniFilter
