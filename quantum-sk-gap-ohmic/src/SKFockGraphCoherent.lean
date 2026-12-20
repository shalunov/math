module

public import SKFockWeightedTotal
public import SKFockRelative

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Finset
open scoped ENNReal InnerProductSpace lp

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

def freeGraphWeight (Ω : J→ℝ) (q : J→ℕ) : ℝ := 1+∑ j,Ω j*(q j : ℝ)

private theorem freeGraphWeight_pos {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (q : J→ℕ) :
    0<freeGraphWeight Ω q := by
  unfold freeGraphWeight
  have hS : 0 ≤ ∑ j,Ω j*(q j : ℝ) := Finset.sum_nonneg (fun j _ => mul_nonneg (hΩ j).le (by positivity))
  linarith

private theorem graphWeight_bound {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j) (q : J→ℕ) :
    freeGraphWeight Ω q ≤ (1+∑ j,Ω j)*(∏ j,(2:ℝ)^(q j)) := by
  classical
  let C : ℝ := ∑ j,Ω j
  have hC : 0≤C := Finset.sum_nonneg (fun j _ => (hΩ j).le)
  have hi (j : J) : Ω j ≤ C := Finset.single_le_sum (fun k _ => (hΩ k).le) (Finset.mem_univ j)
  let N : ℕ := ∑ j, q j
  have hN : (N:ℝ)+1 ≤ (2:ℝ)^N := by
    induction N with
    | zero => norm_num
    | succ n hn =>
        have h : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
        rw [pow_succ,Nat.cast_succ]
        linarith
  have hsum : (∑ j, Ω j*(q j : ℝ)) ≤ C*(N:ℝ) := by
    unfold N
    rw [Nat.cast_sum,Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hi j) (by positivity))
  unfold freeGraphWeight
  calc
    _ ≤ 1+C*(N:ℝ) := add_le_add_right hsum _
    _ ≤ (1+C)*((N:ℝ)+1) := by nlinarith only [hC, (Nat.cast_nonneg (n:=N) : (0:ℝ)≤(N:ℝ))]
    _ ≤ (1+C)*(2:ℝ)^N := mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by unfold N C; rw [Finset.prod_pow_eq_pow_sum]

private theorem abs_finiteAmp (z : J→ℝ) (q : J→ℕ) :
    |finiteFockAmplitude z q| = finiteFockAmplitude (fun j => |z j|) q := by
  unfold finiteFockAmplitude
  rw [Finset.abs_prod]
  apply Finset.prod_congr rfl
  intro j _
  unfold fockAmplitude
  rw [abs_div,abs_pow,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem freeGraph_coherent_mem {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (z : J→ℝ) :
    Memℓp (fun q => freeGraphWeight Ω q*finiteFockAmplitude z q) 2 := by
  let C := 1+∑ j,Ω j
  let v := finiteFockCoherent (fun j => 2*|z j|)
  have hP (q : J→ℕ) : (∏ j,(2:ℝ)^(q j))*|finiteFockAmplitude z q| = v q := by
    rw [finiteFockCoherent_at,abs_finiteAmp]
    unfold finiteFockAmplitude
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    unfold fockAmplitude
    rw [mul_pow,mul_div_assoc]
  have hB (q : J→ℕ) : |freeGraphWeight Ω q*finiteFockAmplitude z q| ≤ C*v q := by
    rw [abs_mul,abs_of_nonneg (freeGraphWeight_pos hΩ q).le,←hP,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (graphWeight_bound hΩ q) (abs_nonneg _)
  apply (SKFock.square_summable_iff _).mp
  have hv := (SKFock.square_summable_iff (⇑v)).mpr (lp.memℓp v)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun q => ?_) (hv.mul_left (C^2))
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hB q) 2
  simpa only [mul_pow] using (by simpa only [sq_abs] using hh :
    (freeGraphWeight Ω q*finiteFockAmplitude z q)^2 ≤ (C*v q)^2)

/-- Density of the actual coherent family in the natural number-Hamiltonian
graph coordinate (1+H_b)u. This is stronger than plain ℓ² totality. -/
theorem finiteFock_freeGraph_dense {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) :
    Dense ((Submodule.span ℝ (range (weightedFockCoherent (freeGraphWeight Ω)
      (freeGraph_coherent_mem hΩ)))) : Set (FiniteBathFock J)) :=
  weightedFock_dense _ (freeGraphWeight_pos hΩ) (freeGraph_coherent_mem hΩ)

#print axioms finiteFock_freeGraph_dense

end SK.PhysicalRenewal.Mehl
