module
public import SKParameterSpread

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

def refreshParam (k : ℕ) (z : (ℕ → ℝ) × ℝ) : (ℕ → ℝ) :=
  Function.update z.1 k z.2

theorem refresh_parameter (k : ℕ) :
    MeasurePreserving (refreshParam k) ((boxLaw).prod (boxSide)) (boxLaw) := by
  have m : Measurable (refreshParam k) := by
    apply measurable_pi_lambda
    intro i
    by_cases y : i = k
    · subst i;simp [refreshParam];exact measurable_snd
    simp only [refreshParam,Function.update_of_ne y]
    exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨m,Measure.eq_infinitePi _ ?_⟩
  intro s B t
  rw [Measure.map_apply m (MeasurableSet.pi s.countable_toSet (fun i _ => t i))]
  by_cases h : k ∈ s
  · have e : refreshParam k ⁻¹' (Set.pi s B) =
        (Set.pi (s.erase k) B) ×ˢ (B k) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_pi,Finset.mem_coe,Set.mem_prod,mem_erase,refreshParam]
      constructor
      · intro q
        exact ⟨fun i u => by simpa [u.1] using q i u.2,by simpa using q k h⟩
      · rintro ⟨a,b⟩ i j
        by_cases r : i = k
        · subst i;simpa
        simpa [r] using a i ⟨r,j⟩
    rw [e,Measure.prod_prod,boxLaw,Measure.infinitePi_pi _ (fun i _ => t i),mul_comm,
      Finset.mul_prod_erase s (fun i => boxSide (B i)) h]
  have e : refreshParam k ⁻¹' (Set.pi s B) =
      (Set.pi s B) ×ˢ (Set.univ : Set (ℝ)) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_pi,Finset.mem_coe,Set.mem_prod,Set.mem_univ,and_true,refreshParam]
    exact forall_congr' fun i => forall_congr' fun j => by
      rw [Function.update_of_ne (show i ≠ k from fun e => h (e ▸ j))]
  rw [e,Measure.prod_prod,boxLaw,Measure.infinitePi_pi _ (fun i _ => t i),measure_univ,mul_one]


-- REPORTS
end SK
end
end
#check SK.refresh_parameter
#print axioms SK.refresh_parameter
