module
public import SKReplicaParts

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

def refreshPower (k : ℕ) (z : PowerDraw n × TensorSample n (k+1)) : PowerDraw n :=
  Function.update z.1 k z.2

theorem refresh_power_law (n k : ℕ) :
    MeasurePreserving (refreshPower (n:=n) k) ((powerLaw n).prod (tensorLaw n (k+1))) (powerLaw n) := by
  have m : Measurable (refreshPower (n:=n) k) := by
    apply measurable_pi_lambda
    intro i
    by_cases y : i = k
    · subst i;simp [refreshPower];exact measurable_snd
    simp only [refreshPower,Function.update_of_ne y]
    exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨m,Measure.eq_infinitePi _ ?_⟩
  intro s B t
  rw [Measure.map_apply m (MeasurableSet.pi s.countable_toSet (fun i _ => t i))]
  by_cases h : k ∈ s
  · have e : refreshPower (n:=n) k ⁻¹' (Set.pi s B) =
        (Set.pi (s.erase k) B) ×ˢ (B k) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_pi,Finset.mem_coe,Set.mem_prod,mem_erase,refreshPower]
      constructor
      · intro q
        exact ⟨fun i u => by simpa [u.1] using q i u.2,by simpa using q k h⟩
      · rintro ⟨a,b⟩ i j
        by_cases r : i = k
        · subst i;simpa
        simpa [r] using a i ⟨r,j⟩
    rw [e,Measure.prod_prod,powerLaw,Measure.infinitePi_pi _ (fun i _ => t i),mul_comm,
      Finset.mul_prod_erase s (fun i => tensorLaw n (i+1) (B i)) h]
  have e : refreshPower (n:=n) k ⁻¹' (Set.pi s B) =
      (Set.pi s B) ×ˢ (Set.univ : Set (TensorSample n (k+1))) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_pi,Finset.mem_coe,Set.mem_prod,Set.mem_univ,and_true,refreshPower]
    exact forall_congr' fun i => forall_congr' fun j => by
      rw [Function.update_of_ne (show i ≠ k from fun e => h (e ▸ j))]
  rw [e,Measure.prod_prod,powerLaw,Measure.infinitePi_pi _ (fun i _ => t i),measure_univ,mul_one]

-- REPORTS
end SK
end
end
#check SK.refresh_power_law
#print axioms SK.refresh_power_law
