module
public import LevelDivisionBorelFiniteSumExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical
open MeasureTheory Set LevelDivision.Code
noncomputable section

variable {S : Type*} [AddCommGroup S]

def leastPositiveAnnihilator (h : ∀ x : S, ∃ n : ℕ, 0 < n ∧ n • x = 0) (x : S) : ℕ :=
  Nat.find (h x)

theorem leastPositiveAnnihilator_spec (h : ∀ x : S, ∃ n : ℕ, 0 < n ∧ n • x = 0) (x : S) :
    0 < leastPositiveAnnihilator h x ∧ leastPositiveAnnihilator h x • x = 0 :=
  Nat.find_spec (h x)

theorem measurable_nsmul_fixed [MeasurableSpace S]
    (hadd : Measurable (fun z : S×S => z.1+z.2)) (n : ℕ) : Measurable (fun x : S => n • x) := by
  induction n with
  | zero => simp only [zero_nsmul]; exact measurable_const
  | succ n ih => simpa only [succ_nsmul,Function.comp_def,id_eq] using hadd.comp (ih.prodMk measurable_id)

theorem leastPositiveAnnihilator_measurable [MeasurableSpace S] [MeasurableSingletonClass S]
    (ha : Measurable (fun z : S×S => z.1+z.2)) (h : ∀ x : S, ∃ n : ℕ, 0 < n ∧ n • x = 0) :
    Measurable (leastPositiveAnnihilator h) := by
  have hm (n : ℕ) : MeasurableSet {x : S | 0 < n ∧ n • x = 0} := by
    by_cases hn : 0 < n
    · simp only [hn,true_and]
      exact measurable_nsmul_fixed ha n (measurableSet_singleton (0:S))
    · simp [hn]
  refine measurable_to_countable' (fun n => ?_)
  have he : (leastPositiveAnnihilator h) ⁻¹' {n} =
      {x : S | 0 < n ∧ n • x = 0} ∩ {x : S | ∀ i : ℕ, i<n → ¬(0 < i ∧ i • x = 0)} := by
    ext x
    exact Nat.find_eq_iff (h x)
  rw [he]
  refine (hm n).inter (measurable_forall _ (fun i => ?_))
  by_cases hi : i<n
  · simp only [hi,true_implies]
    exact (hm i).compl
  · simp [hi]

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.leastPositiveAnnihilator_measurable
