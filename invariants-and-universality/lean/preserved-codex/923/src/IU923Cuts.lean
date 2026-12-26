import IU923Law
import IU923Graph
import IU923Borel
import IU923Transport

open MeasureTheory
open scoped ENNReal

namespace IU923

theorem complement_cuts {ν : Measure B} [IsProbabilityMeasure ν] {S : Set B}
    (hs : MeasurableSet S) :
    (∀ n : ℕ, (n : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) < ν Sᶜ) ↔ ¬ 0 < ν S := by
  constructor
  · intro h hh
    obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt hh.ne'
    have e : ((n : ℝ≥0∞) + 1)⁻¹ < ν S :=
      (ENNReal.inv_le_inv.mpr le_self_add).trans_lt hn
    have ht : (n : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) + 1 / ((n : ℝ≥0∞) + 1) < ν Sᶜ + ν S := by
      exact ENNReal.add_lt_add (h n) (by simpa using e)
    rw [← ENNReal.add_div, ENNReal.div_self (by positivity) (by finiteness), add_comm,
      measure_add_measure_compl hs, measure_univ] at ht
    exact (lt_irrefl _ ht)
  · intro hh n
    rw [(prob_compl_eq_one_iff hs).mpr (le_antisymm (not_lt.mp hh) bot_le),
      ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (by finiteness)), one_mul]
    exact ENNReal.lt_add_right (ENNReal.natCast_ne_top n) one_ne_zero

theorem tag_measurable {P : B × ℕ → Prop} (h : light (natTag id) P) (i : ℕ) :
    MeasurableSet {y | P (y,i)} := by
  refine light_measurable ?_ (h.comp (fun y : B => (y,i)))
  exact continuous_pi fun j => (continuous_of_discreteTopology
    (f := fun n : ℕ => Nat.pair n i)).comp (continuous_apply j)

def HasCuts (ν : Measure B) (P : B × ℕ → Prop) :=
  proj (fun t : ℕ × ℕ × ℕ => fun _ => Encodable.encode t)
    (fun t => (t.2.1 : ℝ≥0∞) / ((t.2.2 : ℝ≥0∞)+1) < ν {y | P (y,t.1)})

theorem light_of_cuts {ν : Measure B} [IsProbabilityMeasure ν] {P : B × ℕ → Prop}
    (h : light (natTag id) P) (hp : HasCuts ν P) (hn : HasCuts ν (fun p => ¬P p)) :
    light (fun n : ℕ => fun _ => n) (fun i => 0 < ν {y | P (y,i)}) := by
  constructor
  · refine ((proj.comp hp (fun i => (i,0,0))).recode (.pair .ident (.pair .zero .zero)) ?_).congr ?_
    · intro i j
      simp [Encodable.encode_prod_val]
    · intro i
      simp
  · let c (i : ℕ) : B := fun _ => i
    let Q (p : ℕ × ℕ) := (p.2 : ℝ≥0∞) / ((p.2 : ℝ≥0∞) + 1) < ν {y | P (y,p.1)}ᶜ
    have hq : proj (natTag c) Q := by
      apply (proj.comp hn (fun p : ℕ × ℕ => (p.1,p.2,p.2))).recode
        (.pair .fst (.pair .snd .snd))
      intro p j
      simp [natTag, c, pairB, Encodable.encode_prod_val]
    exact hq.forall_nat.congr (fun i => complement_cuts (tag_measurable h i))

end IU923

namespace IU923

theorem light_law_pos {ν : Measure B} (hl : law ν) {P : B × ℕ → Prop}
    (h : light (natTag id) P) :
    light (fun n : ℕ => fun _ => n) (fun i => 0 < ν {y | P (y,i)}) := by
  let : IsProbabilityMeasure ν := hl.1
  exact light_of_cuts h (proj_law_threshold hl h.1) (proj_law_threshold hl h.2)

end IU923
