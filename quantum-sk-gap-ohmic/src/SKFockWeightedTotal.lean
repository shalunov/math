module

public import SKFockFiniteCoherent

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Finset
open scoped ENNReal InnerProductSpace lp

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

def occupationInReal (q : J→ℕ) : J→ℝ := fun j => q j

private theorem occupation_embedding : MeasurableEmbedding (occupationInReal (J:=J)) := by
  refine ⟨fun x y h => ?_, measurable_of_countable _, ?_⟩
  · funext j
    exact Nat.cast_injective (congrFun h j)
  · intro s _
    exact (s.to_countable.image occupationInReal).measurableSet

private theorem occupation_coords [DecidableEq J] (L : (J→ℝ) →L[ℝ] ℝ) (q : J→ℕ) :
    L (occupationInReal q) = ∑ j, L (Pi.single j (1:ℝ)) * (q j : ℝ) := by
  rw [← L.sum_comp_single]
  apply Finset.sum_congr rfl
  intro j _
  have hh : Pi.single j (q j : ℝ) = (q j : ℝ) • Pi.single j (1:ℝ) := by
    ext i
    by_cases hi : i=j
    · subst i; simp
    · simp [Pi.single_eq_of_ne hi]
  change L (Pi.single j (q j : ℝ)) = _
  rw [hh,map_smul,smul_eq_mul,mul_comm]

private theorem occupation_amp_factor [DecidableEq J] (L : (J→ℝ) →L[ℝ] ℝ) (q : J→ℕ) :
    finiteFockAmplitude 1 q * Real.exp (L (occupationInReal q)) =
      finiteFockAmplitude (fun j => Real.exp (L (Pi.single j (1:ℝ)))) q := by
  rw [occupation_coords L,Real.exp_sum]
  unfold finiteFockAmplitude
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  unfold fockAmplitude
  rw [Pi.one_apply,one_pow,←Real.exp_nat_mul]
  rw [show (q j : ℝ)*L (Pi.single j (1:ℝ)) = L (Pi.single j (1:ℝ)) * q j by ring]
  ring

/-- Directional Laplace determination on the genuine occupation lattice, with
no finite truncation and no assumptions on a formal tensor-power series. -/
theorem occupation_coeff_zero {c : (J→ℕ)→ℝ}
    (hI : ∀ L : (J→ℝ) →L[ℝ] ℝ, Integrable (fun q => c q*Real.exp (L (occupationInReal q))) Measure.count)
    (hZ : ∀ L : (J→ℝ) →L[ℝ] ℝ, (∫ q, c q*Real.exp (L (occupationInReal q)) ∂Measure.count) = 0) :
    ∀ q, c q=0 := by
  let m : Measure (J→ℝ) := (Measure.count : Measure (J→ℕ)).map occupationInReal
  let hSigma : SigmaFinite m := occupation_embedding.sigmaFinite_map
  let f : (J→ℝ)→ℝ := Function.extend occupationInReal c 0
  have hfm : Measurable f := occupation_embedding.measurable_extend
    (measurable_of_countable _) measurable_const
  have hfc (q : J→ℕ) : f (occupationInReal q) = c q :=
    occupation_embedding.injective.extend_apply _ _ _
  have hm (L : (J→ℝ) →L[ℝ] ℝ) : Measurable (fun x => f x*Real.exp (L x)) :=
    hfm.mul (Real.continuous_exp.comp L.continuous).measurable
  have hIl (L : (J→ℝ) →L[ℝ] ℝ) : Integrable (fun x => f x*Real.exp (L x)) m := by
    apply (integrable_map_measure (hm L).aestronglyMeasurable occupation_embedding.measurable.aemeasurable).mpr
    change Integrable (fun q => f (occupationInReal q)*Real.exp (L (occupationInReal q))) _
    simp_rw [hfc]
    exact hI L
  have hZl (L : (J→ℝ) →L[ℝ] ℝ) : (∫ x, f x*Real.exp (L x) ∂m) = 0 := by
    unfold m
    rw [integral_map occupation_embedding.measurable.aemeasurable (hm L).aestronglyMeasurable]
    simp_rw [hfc]
    exact hZ L
  have hzero := density_zero_of_all_linear_laplace m hIl hZl
  have ha : ∀ᵐ q ∂(Measure.count : Measure (J→ℕ)), f (occupationInReal q) = 0 :=
    ((ae_map_iff occupation_embedding.measurable.aemeasurable
      (hfm (MeasurableSet.singleton 0))).mp hzero)
  exact fun q => (hfc q).symm.trans (Measure.ae_count_iff.mp ha q)

def weightedFockCoherent (w : (J→ℕ)→ℝ)
    (hw : ∀ z : J→ℝ, Memℓp (fun q => w q*finiteFockAmplitude z q) 2) (z : J→ℝ) :
    FiniteBathFock J := ⟨_,hw z⟩

/-- Weighted coherent totality for a strictly positive graph weight whenever
the actual weighted coherent vectors belong to ℓ². -/
theorem weightedFock_total (w : (J→ℕ)→ℝ) (hp : ∀ q, 0<w q)
    (hw : ∀ z : J→ℝ, Memℓp (fun q => w q*finiteFockAmplitude z q) 2)
    (u : FiniteBathFock J)
    (h : ∀ z, ⟪u,weightedFockCoherent w hw z⟫_ℝ=0) : u=0 := by
  classical
  let c (q : J→ℕ) := u q*(w q*finiteFockAmplitude 1 q)
  have hfac (L : (J→ℝ) →L[ℝ] ℝ) (q : J→ℕ) :
      c q*Real.exp (L (occupationInReal q)) =
        u q*(w q*finiteFockAmplitude (fun j => Real.exp (L (Pi.single j (1:ℝ)))) q) := by
    unfold c
    rw [mul_assoc,mul_assoc,occupation_amp_factor]
  have hcnt (z : J→ℝ) : Integrable (fun q => u q*(w q*finiteFockAmplitude z q)) Measure.count := by
    have hh : (2:ℝ≥0∞).toReal.HolderConjugate (2:ℝ≥0∞).toReal := by
      rw [Real.holderConjugate_iff]; norm_num
    exact integrable_count_iff.mpr (by
      have hs : Summable (fun q => ‖u q‖*‖w q*finiteFockAmplitude z q‖) :=
        lp.summable_mul hh u (weightedFockCoherent w hw z)
      simpa only [norm_mul] using hs)
  have hZCnt (z : J→ℝ) : (∫ q, u q*(w q*finiteFockAmplitude z q) ∂Measure.count) = 0 := by
    rw [integral_countable (hcnt z)]
    have hh := h z
    change (∑' q, ⟪u q, w q*finiteFockAmplitude z q⟫_ℝ) = 0 at hh
    simpa [Measure.real,Real.inner_apply,mul_comm,mul_left_comm,mul_assoc] using hh
  have hI (L : (J→ℝ) →L[ℝ] ℝ) : Integrable (fun q => c q*Real.exp (L (occupationInReal q))) Measure.count := by
    simp_rw [hfac]
    exact hcnt _
  have hZ (L : (J→ℝ) →L[ℝ] ℝ) : (∫ q, c q*Real.exp (L (occupationInReal q)) ∂Measure.count) = 0 := by
    simp_rw [hfac]
    exact hZCnt _
  apply lp.ext
  funext q
  have hq := occupation_coeff_zero hI hZ q
  have hg : 0<finiteFockAmplitude 1 q := by
    unfold finiteFockAmplitude
    apply Finset.prod_pos
    intro j _
    unfold fockAmplitude
    simp only [Pi.one_apply,one_pow]
    positivity
  change u q = 0
  exact (mul_eq_zero.mp hq).resolve_right (mul_pos (hp q) hg).ne'

theorem weightedFock_dense (w : (J→ℕ)→ℝ) (hp : ∀q,0<w q)
    (hw : ∀ z : J→ℝ, Memℓp (fun q => w q*finiteFockAmplitude z q) 2) :
    Dense ((Submodule.span ℝ (range (weightedFockCoherent w hw))) : Set (FiniteBathFock J)) := by
  let K : Submodule ℝ (FiniteBathFock J) := Submodule.span ℝ (range (weightedFockCoherent w hw))
  have hK : Kᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro u hu
    rw [Submodule.mem_bot]
    exact weightedFock_total w hp hw u (fun z => (K.mem_orthogonal' u).mp hu _
      (Submodule.subset_span ⟨z,rfl⟩))
  rw [dense_iff_closure_eq]
  change (K.topologicalClosure : Set (FiniteBathFock J)) = univ
  rw [←K.orthogonal_orthogonal_eq_closure,hK,Submodule.bot_orthogonal_eq_top,Submodule.top_coe]

#print axioms occupation_coeff_zero
#print axioms weightedFock_dense

end SK.PhysicalRenewal.Mehl
