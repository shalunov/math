module

public import SKClonePositiveOscillatorFamilyReflection
public import SKClonePositiveMarkNormClosure
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal Classical RealInnerProductSpace
namespace SK

theorem r102_positive_oscillator_mark_summable {β : ℝ} (hb : 0<β) (u w : ℕ→ℝ)
    (hu : ∀ j,0≤u j) (hSum : Summable u) :
    Summable (fun j=>u j • probeMark hb (w j)) := by
  apply hSum.of_norm_bounded
  intro j
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hu j)]
  exact (mul_le_mul_of_nonneg_left (probe_cap hb (w j)) (hu j)).trans_eq (mul_one _)

/-- Actual summable family of positive physical oscillator strengths.
The norm cutoff is removed at each fixed sample and finite volume;
the theorem does not commute this cutoff with the thermodynamic limit. -/
theorem r102_clone_actual_summable_oscillator_finite_reflection {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (u w : ℕ→ℝ) (hu : ∀ j,0<u j) (hw : ∀ j,0<w j)
    (hSum : Summable u) :
    R102MarkedFiniteHalfReflection Γ β 0 (∑' j,u j • probeMark hb (w j)) := by
  let Ks (m : ℕ) := ∑ j : Fin m,u j.val • probeMark hb (w j.val)
  have hss := r102_positive_oscillator_mark_summable hb u w (fun j=>(hu j).le) hSum
  have hK : Tendsto Ks atTop (𝓝 (∑' j,u j • probeMark hb (w j))) := by
    have hEq : Ks=(fun m=>∑ j∈Finset.range m,u j • probeMark hb (w j)) := by
      funext m
      exact Fin.sum_univ_eq_sum_range (fun j : ℕ=>u j • probeMark hb (w j)) m
    rw [hEq]
    exact hss.hasSum.tendsto_sum_nat
  apply r102_original_marked_reflection_from_data hg hb
  apply r102_original_marked_cylinder_data_norm_limit hg hb hK
  intro m n g S hs
  exact r102_clone_actual_oscillator_family_finite_cylinder hg hb
    (fun j : Fin m=>u j.val) (fun j=>w j.val) (fun j=>hu j.val) (fun j=>hw j.val) g hs

end SK
#print axioms SK.r102_positive_oscillator_mark_summable
#print axioms SK.r102_clone_actual_summable_oscillator_finite_reflection
