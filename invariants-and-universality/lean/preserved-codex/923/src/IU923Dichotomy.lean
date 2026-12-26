import IU923Base
import Mathlib.Topology.Baire.BaireMeasurable

/-! Zero-one laws on the physical array. In both proofs it suffices to
have invariance under changes in finitely many whole rows. -/

open Set Filter MeasureTheory InvariantsUniversality.RowPermutation
open scoped Topology

namespace IU923

theorem F_of_finite_rows {x z : W} {s : Set ℕ} (hs : s.Finite)
    (h : ∀ i, i ∉ s → x i = z i) : F x z := by
  refine hs.subset fun i hi => ?_
  by_contra hn
  apply hi
  simp [h i hn]

private theorem relative_empty : relative ∅ = μ.prod μ := by
  have h : both ∅ = Prod.snd := by
    funext z
    ext i j <;> simp [both, pin]
  rw [relative, h, Measure.map_snd_prod, measure_univ, one_smul]

/-- The finite swaps have no mass on the rectangle A × Aᶜ.
With no shared rows their limiting law is the independent product. -/
theorem measure_dichotomy {A : Set W} (hA : MeasurableSet A)
    (hi : ∀ x z, F x z → (x ∈ A ↔ z ∈ A)) : 0 < μ A ↔ μ Aᶜ = 0 := by
  constructor
  · intro hp
    obtain ⟨g, hg⟩ := growing (part := fun _ => ()) (fun _ => by simp [Set.infinite_univ]) ∅
    have hzero (n : ℕ) : (joining (g n)).real (A ×ˢ Aᶜ) = 0 := by
      have hnone : (fun x => (x, act (g n) x)) ⁻¹' (A ×ˢ Aᶜ) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x hx
        have hF : F x (act (g n) x) :=
          F_of_finite_rows (hg n).finite fun i hn => by
            change ¬g n i ≠ i at hn
            rw [act, not_not.mp hn]
        exact hx.2 ((hi _ _ hF).mp hx.1)
      rw [joining, measureReal_def, Measure.map_apply (pair_m _) (hA.prod hA.compl),
        hnone, measure_empty, ENNReal.toReal_zero]
    have ht := borel_rect hg hA hA.compl
    simp only [hzero, relative_empty] at ht
    have hz := tendsto_nhds_unique ht (tendsto_const_nhds (x := 0))
    rw [measureReal_eq_zero_iff, Measure.prod_prod] at hz
    exact (mul_eq_zero.mp hz).resolve_left hp.ne'
  · intro hz
    have h := measure_add_measure_compl (μ := μ) hA
    rw [hz, add_zero, measure_univ] at h
    rw [h]
    exact zero_lt_one

/-- Translate precisely those bits where x and y disagree in the first n rows. -/
private def shiftRows (x y : W) (n : ℕ) (z : W) : W :=
  fun i j => if i < n ∧ x i j ≠ y i j then !z i j else z i j

private theorem shiftRows_F (x y : W) (n : ℕ) (z : W) : F z (shiftRows x y n z) := by
  refine F_of_finite_rows (Set.finite_lt_nat n) fun i hi => ?_
  change ¬i < n at hi
  funext j
  simp [shiftRows, hi]

private theorem continuous_shiftRows (x y : W) (n : ℕ) : Continuous (shiftRows x y n) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_of_discreteTopology (f := fun b : Bool =>
    if i < n ∧ x i j ≠ y i j then !b else b)).comp (continuous_apply_apply i j)

private def rowHomeomorph (x y : W) (n : ℕ) : W ≃ₜ W :=
  let h : Function.Involutive (shiftRows x y n) := by
    intro z
    funext i j
    by_cases he : i < n ∧ x i j ≠ y i j <;> simp [shiftRows, he]
  { toFun := shiftRows x y n
    invFun := shiftRows x y n
    left_inv := h
    right_inv := h
    continuous_toFun := continuous_shiftRows x y n
    continuous_invFun := continuous_shiftRows x y n }

private theorem shiftRows_limit (x y : W) :
    Tendsto (fun n => shiftRows x y n x) atTop (𝓝 y) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with n hn
  funext j
  unfold shiftRows
  cases x i j <;> cases y i j <;> simp [hn]

private theorem residual_open_nonempty {A : Set W}
    (hA : MeasurableSet A) (h : ¬ IsMeagre A) :
    ∃ U : Set W, IsOpen U ∧ U.Nonempty ∧ ∀ᶠ x in residual W, x ∈ A ↔ x ∈ U := by
  obtain ⟨U, ho, he⟩ := hA.residualEq_isOpen
  have he' := eventuallyEqSet_iff.mp he
  refine ⟨U, ho, ?_, he'⟩
  by_contra hn
  exact h (he'.mono fun x hx hmem => hn ⟨x, hx.mp hmem⟩)

/-- If both sides are nonmeagre, approximate each by a nonempty open set.
A finite row translation brings those opens into contact, contradicting
invariance at a point of simultaneous residual agreement. -/
theorem category_dichotomy {A : Set W} (hA : MeasurableSet A)
    (hi : ∀ x z, F x z → (x ∈ A ↔ z ∈ A)) : ¬ IsMeagre A ↔ IsMeagre Aᶜ := by
  constructor
  · intro hn
    by_contra hc
    obtain ⟨U, hu, ⟨x, hx⟩, he⟩ := residual_open_nonempty hA hn
    obtain ⟨V, hv, ⟨y, hy⟩, hf⟩ := residual_open_nonempty hA.compl hc
    obtain ⟨n, hn⟩ := ((shiftRows_limit x y).eventually (hv.eventually_mem hy)).exists
    have ht := tendsto_residual_of_isOpenMap (continuous_shiftRows x y n)
      (rowHomeomorph x y n).isOpenMap
    have hd := dense_of_mem_residual (he.and (ht.eventually hf))
    obtain ⟨z, ⟨hzu, hzv⟩, hu', hv'⟩ := hd.inter_open_nonempty _
      (hu.inter (hv.preimage (continuous_shiftRows x y n))) ⟨x, hx, hn⟩
    exact (hv'.mpr hzv) ((hi _ _ (shiftRows_F x y n z)).mp (hu'.mpr hzu))
  · intro h
    exact not_isMeagre_of_mem_residual (by simpa only [IsMeagre, compl_compl] using h)

end IU923
