module
public import EACTightLogSpan2A

/-!
# Theorem 2A. Character classes modulo algebraic endpoints

The group exp Γ is divisible. A fixed integral character relation
modulo the algebraic sample field gives a fixed translate of the
original arguments. Formal logarithmic differentiation on Γ uses
sampled rational coefficients, with no bounded-denominator hypothesis.
-/
@[expose] public section
noncomputable section
open Set Filter
namespace EAC.Theorem2A
variable {ι κ : Type} {n : ℕ} {a : Vec n} {U : Ultrafilter ι}

def InShift (a : Vec n) (z : Ultra U) : Prop :=
  ∃ c ∈ Gamma a, z / algebraMap ℂ (Ultra U) (Complex.exp c) ∈ algSamples U

def varyingRat (U : Ultrafilter ι) (f : ι → ℚ) : algSamples U :=
  ⟨sample U (fun i => (f i : ℂ)),algSamples_mem.mpr
    (Eventually.of_forall fun i => isAlgebraic_ratCast ℚ (f i))⟩

theorem varyingRat_const (U : Ultrafilter ι) (q : ℚ) :
    varyingRat U (fun _ => q) = (q : algSamples U) := by
  apply Subtype.ext
  change algebraMap ℂ (Ultra U) (q : ℂ) = algebraMap (algSamples U) (Ultra U) q
  rw [map_ratCast,map_ratCast]

theorem sample_sum [Fintype κ] (U : Ultrafilter ι) (v : κ → ι → ℂ) :
    sample U (fun i => ∑ j, v j i) = ∑ j, sample U (v j) := by
  rw [← map_sum]
  exact congrArg _ (funext fun _ => (Finset.sum_apply ..).symm)

theorem sample_prod [Fintype κ] (U : Ultrafilter ι) (v : κ → ι → ℂ) :
    sample U (fun i => ∏ j, v j i) = ∏ j, sample U (v j) := by
  rw [← map_prod]
  exact congrArg _ (funext fun _ => (Finset.prod_apply ..).symm)

theorem span_representatives {f : ι → ℂ}
    (h : ∀ᶠ i in (U : Filter ι), f i ∈ Gamma a) :
    ∃ r : Fin n → ι → ℚ, ∀ᶠ i in (U : Filter ι), ∑ j, r j i • a j = f i := by
  classical
  have hr (i : ι) : ∃ q : Fin n → ℚ, f i ∈ Gamma a → ∑ j, q j • a j = f i := by
    by_cases hi : f i ∈ Gamma a
    · obtain ⟨q,hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hi
      exact ⟨q,fun _ => hq⟩
    exact ⟨0,fun he => (hi he).elim⟩
  choose q hq using hr
  exact ⟨fun j i => q i j,h.mono fun i hi => hq i hi⟩

theorem sample_span_linear {f : ι → ℂ} {r : Fin n → ι → ℚ}
    (hr : ∀ᶠ i in (U : Filter ι), ∑ j, r j i • a j = f i) (L : ℂ →ₗ[ℚ] ℂ) :
    sample U (fun i => L (f i)) =
      ∑ j, varyingRat U (r j) • algebraMap ℂ (Ultra U) (L (a j)) := by
  change sample U (fun i => L (f i)) =
    ∑ j, sample U (fun i => (r j i : ℂ) * L (a j))
  rw [← sample_sum]
  apply sample_eq.mpr
  exact hr.mono fun i hi => by dsimp only; rw [← hi,map_sum]; simp only [map_smul]; simp only [Rat.smul_def]

theorem sample_span_mixed {f : ι → ℂ}
    (hf : ∀ᶠ i in (U : Filter ι), f i ∈ Gamma a) :
    sample U f ∈ mixedField U := by
  obtain ⟨r,hr⟩ := span_representatives hf
  have he := sample_span_linear hr (LinearMap.id : ℂ →ₗ[ℚ] ℂ)
  change sample U f = ∑ j, varyingRat U (r j) • algebraMap ℂ (Ultra U) (a j) at he
  rw [he]
  exact Subalgebra.sum_mem (mixedField U).toSubalgebra fun i _ =>
    (mixedField U).toSubalgebra.smul_mem (mixed_constant _) _

abbrev endpt (U : Ultrafilter ι) (c : ℂ) := algebraMap ℂ (Ultra U) (Complex.exp c)

theorem endpt_ne (U : Ultrafilter ι) (c : ℂ) : endpt U c ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap ℂ (Ultra U)).injective).mpr (Complex.exp_ne_zero c)

theorem sample_log_span {f : ι → ℂ}
    (hf : ∀ᶠ i in (U : Filter ι), f i ∈ Gamma a) :
    ∃ q : Fin n → algSamples U, ∀ D : Derivation ℚ ℂ ℂ,
      liftDeriv U D (sampleExp U f) / sampleExp U f =
        ∑ j, q j • (liftDeriv U D (endpt U (a j)) / endpt U (a j)) := by
  obtain ⟨r,hr⟩ := span_representatives hf
  refine ⟨fun j => varyingRat U (r j),fun D => ?_⟩
  rw [sampleExp_dlog,sample_span_linear hr (logExp D)]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z : Ultra U => varyingRat U (r i) • z)
    (map_div₀ (algebraMap ℂ (Ultra U)) (D (Complex.exp (a i))) (Complex.exp (a i)))

theorem algSamples_of_zpow {z : Ultra U} {m : ℤ} (hm : m ≠ 0)
    (h : z ^ m ∈ algSamples U) : z ∈ algSamples U := by
  have he : z ^ m.natAbs ∈ algSamples U := by
    rw [← zpow_natCast,Int.natCast_natAbs]
    rcases le_total 0 m with h₀ | h₀
    · rwa [abs_of_nonneg h₀]
    rw [abs_of_nonpos h₀,zpow_neg]
    exact inv_mem h
  exact algSamples_closed (IsAlgebraic.of_pow (Int.natAbs_pos.mpr hm)
    (isAlgebraic_algebraMap (R := algSamples U) (A := Ultra U) ⟨_,he⟩))

theorem lin_mem_Gamma (a : Vec n) (b : Row n) : lin b a ∈ Gamma a := by
  unfold lin
  apply Submodule.sum_mem
  intro j _
  simpa only [Rat.smul_def, Rat.cast_intCast] using
    (Gamma a).smul_mem (b j : ℚ) (Submodule.subset_span (mem_range_self j) : a j ∈ Gamma a)

theorem shift_from_character {z : Ultra U} {m : ℤ} (hm : m ≠ 0)
    (b : Row n) (h : z^m * (∏ i, endpt U (a i) ^ b i) ∈ algSamples U) :
    InShift a z := by
  let c := -(m : ℚ)⁻¹ • lin b a
  have he : (m : ℂ)*c = -lin b a := by
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    simp only [c,Rat.smul_def,Rat.cast_neg,Rat.cast_inv,Rat.cast_intCast]
    field_simp
  have hb : endpt U c ^ m = (∏ i, endpt U (a i) ^ b i)⁻¹ := by
    unfold endpt
    rw [← map_zpow₀,← Complex.exp_int_mul,he,Complex.exp_neg,map_inv₀,← chi_expo]
    simp only [chi,expo,map_prod,map_zpow₀]
  refine ⟨c,(Gamma a).smul_mem _ (lin_mem_Gamma a b),algSamples_of_zpow hm ?_⟩
  change (z / endpt U c)^m ∈ algSamples U
  rwa [div_zpow,hb,div_inv_eq_mul]

end EAC.Theorem2A
end
