module
public import EACTightDifferentialIndep2A

/-!
# Theorem 2A. Independence of sampled exponentials over the mixed field

If no nonzero integer character has a fixed translate into the algebraic
sample field, distinct monomials give a linearly independent family.
This is applied to arbitrary samples from the finite rational span.
-/
@[expose] public section
noncomputable section
open Set Filter
namespace EAC.Theorem2A
variable {ι κ : Type} {n m : ℕ} {a : Vec n} {U : Ultrafilter ι}

theorem ai_of_indep_monomials {F K : Type} [Field F] [Field K] [Algebra F K]
    [Fintype κ] {y : κ → K}
    (hi : LinearIndependent F (fun v : κ →₀ ℕ => ∏ i, y i ^ v i)) :
    AlgebraicIndependent F y := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  have hz : (∑ v ∈ p.support, p.coeff v • (∏ i, y i ^ v i)) = 0 := by
    rw [p.as_sum,map_sum] at hp
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) hp
    rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Algebra.smul_def]
  ext v
  rw [AddMonoidAlgebra.coeff_zero]
  by_contra hv
  exact hv ((linearIndependent_iff'.mp hi p.support p.coeff hz) v
    (MvPolynomial.mem_support_iff.mpr hv))

def rowSample (U : Ultrafilter ι) (x : ι → Vec m) (b : Row m) :=
  sampleExp U (fun i => lin b (x i))

theorem rowSample_ne (U : Ultrafilter ι) (x : ι → Vec m) (b : Row m) :
    rowSample U x b ≠ 0 := sampleExp_ne_zero _ _

theorem rowSample_prod (U : Ultrafilter ι) (x : ι → Vec m) (b : Row m) :
    rowSample U x b = ∏ j, sampleExp U (fun i => x i j) ^ b j := by
  change sample U (fun i => Complex.exp (lin b (x i))) =
    ∏ j, sample U (fun i => expo (x i) j ^ b j)
  simp_rw [← chi_expo]
  exact sample_prod U (fun j i => expo (x i) j ^ b j)

theorem lin_combo_mem_Gamma {x : Vec m} (h : ∀ j, x j ∈ Gamma a) (b : Row m) :
    lin b x ∈ Gamma a := by
  unfold lin
  apply Submodule.sum_mem
  intro j _
  simpa only [Rat.smul_def,Rat.cast_intCast] using (Gamma a).smul_mem (b j : ℚ) (h j)

theorem lin_sub_row (u v : Row m) (x : Vec m) : lin (u-v) x = lin u x - lin v x := by
  simp only [lin,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

theorem sampled_exp_transcendental {f : ι → ℂ}
    (hf : ∀ᶠ i in (U : Filter ι), f i ∈ Gamma a)
    (hd : ¬ InShift a (sampleExp U f)) :
    Transcendental (mixedField U) (sampleExp U f) := by
  intro halg
  obtain ⟨q,hq⟩ := sample_log_span hf
  exact hd (inShift_of_log_span (sampleExp_ne_zero _ _) (ControlsD.alg halg) q hq)

theorem sampled_exp_algebraic_independent {x : ι → Vec m}
    (hx : ∀ᶠ i in (U : Filter ι), ∀ j, x i j ∈ Gamma a)
    (hd : ∀ b : Row m, b ≠ 0 → ¬ InShift a (rowSample U x b)) :
    AlgebraicIndependent (mixedField U) (fun j => sampleExp U (fun i => x i j)) := by
  classical
  let b (v : Fin m →₀ ℕ) : Row m := fun j => v j
  let f (v : Fin m →₀ ℕ) (i : ι) := lin (b v) (x i)
  have hf (v : Fin m →₀ ℕ) : ∀ᶠ i in (U : Filter ι), f v i ∈ Gamma a :=
    hx.mono fun _ h => lin_combo_mem_Gamma h _
  have hne (v w : Fin m →₀ ℕ) (hne : v ≠ w) : b v - b w ≠ 0 := by
    intro he
    apply hne
    ext j
    exact Int.ofNat_injective (congrFun (sub_eq_zero.mp he) j)
  have he (v w : Fin m →₀ ℕ) (h : v ≠ w) : ¬ InShift a (sampleExp U (f v - f w)) := by
    have hs : f v - f w = fun i => lin (b v - b w) (x i) :=
      funext fun _ => (lin_sub_row _ _ _).symm
    rw [hs]
    exact hd _ (hne v w h)
  have ht : (fun v : Fin m →₀ ℕ => sampleExp U (f v)) =
      (fun v : Fin m →₀ ℕ => ∏ j, sampleExp U (fun i => x i j) ^ v j) := by
    funext v
    change rowSample U x (b v) = _
    simp only [rowSample_prod,b,zpow_natCast]
  apply ai_of_indep_monomials
  rw [← ht]
  exact sampled_exp_linear_independent hf he

end EAC.Theorem2A
end
