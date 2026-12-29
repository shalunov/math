import RR.Routing
open Finset MeasureTheory
open scoped Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open RR.Generators
namespace RR.Fourier
noncomputable section
variable {n : ℕ} (side : Bool) (D : Finset (Finset ℕ)) (c : Finset ℕ → ℝ)

def omitSet (s : Letter n) := D.filter (fun A => ¬ good side s A)

theorem omit_sum :
    (∑ s : Letter n, ∑ A ∈ omitSet side D s, c A ^ 2) ≤ ∑ A ∈ D, c A ^ 2 := by
  simp only [omitSet,sum_filter]
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro A _
  by_cases h : ∃ s : Letter n, ¬ good side s A
  · obtain ⟨s,u⟩ := h
    rw [sum_eq_single_of_mem s (mem_univ s)]
    · exact le_of_eq (ite_eq_left u)
    intro t _ g
    exact ite_eq_right (fun v => g (unique_bad v u))
  push Not at h
  simp [h,sq_nonneg]

def err (s : Letter n) := poly (omitSet side D s) (route side s) c
def kept (n : ℕ) :=
  poly ((univ ×ˢ D).filter fun p : Letter n × Finset ℕ => good side p.1 p.2)
    (fun p => route side p.1 p.2) (fun p => c p.2)

theorem err_cont (s : Letter n) : Continuous (err side D c s) := poly_cont _ _ _
theorem kept_cont (n : ℕ) : Continuous (kept side D c n) := poly_cont _ _ _

theorem decompose (n : ℕ) (x : Tape) :
    (∑ s : Letter n, poly D id c (action side s x)) =
    kept side D c n x + ∑ s : Letter n, err side D c s x := by
  simp only [kept,err,poly,omitSet,sum_filter,sum_product,id_eq,compose]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  by_cases h : good side s A <;> simp [h]

theorem err_energy (n : ℕ) :
    (∫ x, (∑ s : Letter n, err side D c s x)^2 ∂fairHaar) ≤
      (Fintype.card (Letter n) : ℝ) * ∑ A ∈ D, c A^2 := by
  let d : ℝ := Fintype.card (Letter n)
  have c1 : Continuous (fun x => (∑ s : Letter n, err side D c s x)^2) :=
    (continuous_finsetSum _ fun _ _ => err_cont _ _ _ _).pow 2
  have c2 : Continuous (fun x => d * ∑ s : Letter n, (err side D c s x)^2) :=
    continuous_const.mul (continuous_finsetSum _ fun _ _ => (err_cont _ _ _ _).pow 2)
  refine (integral_mono (integr c1) (integr c2) ?_).trans ?_
  · intro x
    simpa [d] using (sum_mul_sq_le_sq_mul_sq univ (fun _ : Letter n => (1:ℝ))
      (fun s => err side D c s x))
  rw [integral_const_mul,integral_finsetSum (f:=fun s x => (err side D c s x)^2) univ
    (fun s _ => integr ((err_cont side D c s).pow 2))]
  have h (s : Letter n) := parseval (omitSet side D s) (route side s) c (route_inj _ _).injOn
  unfold err
  simp_rw [h]
  exact mul_le_mul_of_nonneg_left (omit_sum side D c) (Nat.cast_nonneg _)

theorem kept_energy (n : ℕ) (z : ∀ A ∈ D, A.Nonempty) :
    (∫ x, (kept side D c n x)^2 ∂fairHaar) ≤
      (Fintype.card (Letter n) : ℝ) * ∑ A ∈ D, c A^2 := by
  unfold kept
  rw [parseval _ _ _ (route_good _ _ z)]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans ?_
  simp [sum_product]

theorem spectral (n : ℕ) (z : ∀ A ∈ D, A.Nonempty) :
    (∫ x, (∑ s : Letter n, poly D id c (action side s x))^2 ∂fairHaar) ≤
      4 * Fintype.card (Letter n) * ∑ A ∈ D, c A^2 := by
  let g := kept side D c n
  let b := fun x => ∑ s : Letter n, err side D c s x
  have u : Continuous g := kept_cont _ _ _ _
  have v : Continuous b := continuous_finsetSum _ fun _ _ => err_cont _ _ _ _
  have k : Integrable (fun x => 2*(g x)^2) fairHaar := (integr (u.pow 2)).const_mul _
  have l : Integrable (fun x => 2*(b x)^2) fairHaar := (integr (v.pow 2)).const_mul _
  simp_rw [decompose side D c n]
  have p : (∫ x, (g x + b x)^2 ∂fairHaar) ≤ (∫ x, 2*(g x)^2 + 2*(b x)^2 ∂fairHaar) :=
    integral_mono (integr ((u.add v).pow 2)) (k.add l) fun x => by
      change (g x + b x)^2 ≤ 2*(g x)^2 + 2*(b x)^2
      nlinarith [sq_nonneg (g x - b x)]
  rw [integral_add k l,integral_const_mul,integral_const_mul] at p
  unfold g b at p
  linarith [kept_energy side D c n z,err_energy side D c n]
end
end RR.Fourier
