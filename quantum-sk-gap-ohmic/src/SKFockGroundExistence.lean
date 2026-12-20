module

public import SKFockGroundRow

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

variable {I : Type*}

theorem finite_energy_sublevel_from_gibbs (ell : I → ℝ)
    (hs : Summable (fun i => Real.exp (-ell i))) (T : ℝ) : {i | ell i ≤ T}.Finite := by
  have hh : ∀ᶠ i in Filter.cofinite, Real.exp (-ell i) < Real.exp (-T) :=
    hs.tendsto_cofinite_zero.eventually (Iio_mem_nhds (Real.exp_pos _))
  apply (Filter.eventually_cofinite.mp hh).subset
  intro i hi hlt
  have hc : Real.exp (-T) ≤ Real.exp (-ell i) := Real.exp_le_exp.mpr (neg_le_neg hi)
  exact not_lt_of_ge hc hlt

theorem minimum_energy_of_gibbs [Nonempty I] (ell : I → ℝ)
    (hs : Summable (fun i => Real.exp (-ell i))) : ∃ i₀, ∀ i, ell i₀ ≤ ell i := by
  classical
  let i : I := Classical.choice inferInstance
  let s := (finite_energy_sublevel_from_gibbs ell hs (ell i)).toFinset
  have hi : i ∈ s := by simp [s]
  let t := s.image ell
  have ht : t.Nonempty := ⟨ell i, Finset.mem_image_of_mem ell hi⟩
  obtain ⟨i₀, hi₀, he⟩ := Finset.mem_image.mp (Finset.min'_mem t ht)
  refine ⟨i₀, fun j => ?_⟩
  by_cases hj : ell j ≤ ell i
  · rw [he]
    exact Finset.min'_le t _ (Finset.mem_image_of_mem ell (by simpa [s] using hj))
  · have hi₀' : ell i₀ ≤ ell i := by simpa [s] using hi₀
    exact hi₀'.trans (le_of_not_ge hj)

theorem isolated_above_energy_minimum (ell : I → ℝ) (hs : Summable (fun i => Real.exp (-ell i)))
    (i₀ : I) (_hmin : ∀ i, ell i₀ ≤ ell i) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, ell i₀ < ell i → d ≤ ell i - ell i₀ := by
  classical
  let s := (finite_energy_sublevel_from_gibbs ell hs (ell i₀ + 1)).toFinset
  let t := insert 1 ((s.filter fun i => ell i₀ < ell i).image fun i => ell i - ell i₀)
  have ht : t.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨t.min' ht, ?_, fun i hi => ?_⟩
  · rcases Finset.mem_insert.mp (Finset.min'_mem t ht) with h | h
    · rw [h]
      norm_num
    · obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp h
      rw [← hj']
      exact sub_pos.mpr (Finset.mem_filter.mp hj).2
  · by_cases h : ell i ≤ ell i₀ + 1
    · apply Finset.min'_le t _
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨by simpa [s] using h, hi⟩))
    · have h1 : t.min' ht ≤ 1 := Finset.min'_le t _ (Finset.mem_insert_self _ _)
      exact h1.trans (by linarith)

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- A countable domain-correct frame with an actual lowest eigenvector and
strict separation from every energy greater than that eigenvalue. Ground-state
multiplicity is not replaced by a simplicity assumption. -/
theorem original_countable_ground_frame (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) :
    ∃ (I : Type) (_ : Countable I) (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ)
      (u : I → bathDomain Ω) (i₀ : I) (d : ℝ),
      (∀ i, (u i : Fock L) = b i) ∧
      (∀ i, coupled Ω hΩ Γ g (u i) = ell i • b i) ∧
      (∀ i, ell i₀ ≤ ell i) ∧ 0 < d ∧
      ∀ i, ell i₀ < ell i → d ≤ ell i - ell i₀ := by
  classical
  obtain ⟨I, hI, b, ell, hb⟩ := original_countable_real_eigenbasis Ω hΩ Γ g
  have hn : Nonempty I := by
    by_contra hn
    have := not_nonempty_iff.mp hn
    have h := (occupation_mode_parseval b (false, fun _ => 0)).2
    simp at h
  choose u hu he using hb
  have hs := original_gibbs_summable Ω hΩ Γ g b ell (fun i => ⟨u i, hu i, he i⟩) 1
    (zero_lt_one : (0 : ℝ) < 1)
  have hh : Summable (fun i => Real.exp (-ell i)) := by simpa using hs
  obtain ⟨i₀, hi⟩ := minimum_energy_of_gibbs ell hh
  obtain ⟨d, hd, hsep⟩ := isolated_above_energy_minimum ell hh i₀ hi
  exact ⟨I, hI, b, ell, u, i₀, d, hu, he, hi, hd, hsep⟩

end SKFock

#print axioms SKFock.finite_energy_sublevel_from_gibbs
#print axioms SKFock.original_countable_ground_frame
