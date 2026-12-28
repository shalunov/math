module
public import EACTightSamples2A

/-!
# Theorem 2A. Coefficient fields of sample families

Linear independence transfers from the entries of each sample to
the germ over the field of sampled coefficients. In particular the
germs with algebraic values form a relatively algebraically closed
subfield. No uniform degree of the algebraic numbers is presumed.
-/
@[expose] public section
noncomputable section
open Filter Set
namespace EAC.Theorem2A
variable {ι κ : Type} {U : Ultrafilter ι}

def sampleField (U : Ultrafilter ι) (F : Subfield ℂ) : Subfield (Ultra U) where
  carrier := {z | ∃ f : ι → ℂ, sample U f = z ∧ ∀ᶠ i in (U : Filter ι), f i ∈ F}
  zero_mem' := ⟨0,map_zero _,Eventually.of_forall fun _ => F.zero_mem⟩
  one_mem' := ⟨1,map_one _,Eventually.of_forall fun _ => F.one_mem⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f+g,map_add ..,(hf.and hg).mono fun _ h => F.add_mem h.1 h.2⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f*g,map_mul ..,(hf.and hg).mono fun _ h => F.mul_mem h.1 h.2⟩
  neg_mem' := by
    rintro _ ⟨f,rfl,hf⟩
    exact ⟨-f,map_neg ..,hf.mono fun _ h => F.neg_mem h⟩
  inv_mem' := by
    rintro _ ⟨f,rfl,hf⟩
    exact ⟨f⁻¹,rfl,hf.mono fun _ h => F.inv_mem h⟩

theorem sample_mem {F : Subfield ℂ} {f : ι → ℂ} :
    sample U f ∈ sampleField U F ↔ ∀ᶠ i in (U : Filter ι), f i ∈ F := by
  constructor
  · rintro ⟨g,he,hg⟩
    exact (hg.and (sample_eq.mp he)).mono fun i h => h.2 ▸ h.1
  · exact fun h => ⟨f,rfl,h⟩

theorem constant_mem_sampleField {F : Subfield ℂ} {c : ℂ} :
    algebraMap ℂ (Ultra U) c ∈ sampleField U F ↔ c ∈ F := by
  rw [← sample_const,sample_mem]
  exact eventually_const

theorem sampleField_rep (F : Subfield ℂ) (z : sampleField U F) :
    ∃ f : ι → F, sample U (fun i => (f i : ℂ)) = z.val := by
  classical
  obtain ⟨g,eg,hg⟩ := z.property
  refine ⟨fun i => if h : g i ∈ F then ⟨g i,h⟩ else 0,?_⟩
  rw [← eg,sample_eq]
  exact hg.mono fun i hi => by simp [hi]

theorem sample_linear_independent {F : Subfield ℂ} {v : ι → κ → ℂ}
    (hi : ∀ᶠ i in (U : Filter ι), LinearIndependent F (v i)) :
    LinearIndependent (sampleField U F) (fun j => sample U (fun i => v i j)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg j hj
  choose f hf using fun k => sampleField_rep F (g k)
  have he : sample U (fun i => ∑ k ∈ s, f k i • v i k) = 0 := by
    let w (k : κ) (i : ι) := (f k i : ℂ) * v i k
    have eq : (fun i => ∑ k ∈ s, f k i • v i k) = ∑ k ∈ s, w k := by
      funext i
      rw [Finset.sum_apply]
      rfl
    rw [eq,map_sum]
    refine (Finset.sum_congr rfl (fun k _ => ?_)).trans hg
    change sample U ((fun i => (f k i : ℂ)) * (fun i => v i k)) = _
    rw [map_mul,hf]
    rfl
  apply Subtype.ext
  change (g j).val = 0
  rw [← hf,sample_zero]
  exact (hi.and (sample_zero.mp he)).mono fun i h =>
    congrArg Subtype.val ((linearIndependent_iff'.mp h.1) s (fun k => f k i) h.2 j hj)

theorem independent_powers_iff {F K : Type} [Field F] [Field K] [Algebra F K] (x : K) :
    LinearIndependent F (fun i : ℕ => x^i) ↔ Transcendental F x := by
  classical
  constructor
  · intro hi h
    obtain ⟨p,hp,hz⟩ := h
    rw [Polynomial.aeval_eq_sum_range] at hz
    have h₁ := linearIndependent_iff'.mp hi _ p.coeff hz p.natDegree
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
    exact Polynomial.leadingCoeff_ne_zero.mpr hp h₁
  · intro ht
    rw [linearIndependent_iff']
    intro s g hg j hj
    let P : Polynomial F := ∑ i ∈ s, Polynomial.C (g i) * Polynomial.X^i
    have hP : P = 0 := by
      apply transcendental_iff_injective.mp ht
      simpa only [P,map_sum,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
        map_zero,Algebra.smul_def] using hg
    have hh := congrArg (fun p : Polynomial F => p.coeff j) hP
    simp [P,hj] at hh
    exact hh

theorem sample_transcendental {F : Subfield ℂ} {f : ι → ℂ}
    (h : ∀ᶠ i in (U : Filter ι), Transcendental F (f i)) :
    Transcendental (sampleField U F) (sample U f) := by
  rw [← independent_powers_iff]
  have hi := sample_linear_independent (F := F) (U := U) (v := fun i j => f i ^ (j : ℕ))
    (h.mono fun _ ht => (independent_powers_iff (F := F) _).mpr ht)
  have eq (j : ℕ) : sample U (fun i => f i ^ j) = (sample U f)^j := map_pow _ f j
  simpa only [eq] using hi

abbrev algNumbers := algebraicClosure ℚ ℂ
abbrev algSamples (U : Ultrafilter ι) := sampleField U algNumbers.toSubfield

theorem algSamples_mem {f : ι → ℂ} :
    sample U f ∈ algSamples U ↔ ∀ᶠ i in (U : Filter ι), IsAlgebraic ℚ (f i) := by
  rw [sample_mem]
  exact eventually_congr (Eventually.of_forall fun _ => mem_algebraicClosure_iff)

theorem algSamples_closed {z : Ultra U} (hz : IsAlgebraic (algSamples U) z) :
    z ∈ algSamples U := by
  obtain ⟨f,rfl⟩ := sample_surjective U z
  by_contra hn
  rw [algSamples_mem] at hn
  have ht := Ultrafilter.eventually_not.mpr hn
  exact sample_transcendental (F := algNumbers.toSubfield)
    (ht.mono fun i hi => (show Transcendental ℚ (f i) from hi).extendScalars algNumbers) hz

theorem transcendental_constant {c : ℂ} (h : Transcendental ℚ c) :
    Transcendental (algSamples U) (algebraMap ℂ (Ultra U) c) := by
  intro ha
  exact h (mem_algebraicClosure_iff.mp (constant_mem_sampleField.mp (algSamples_closed ha)))

end EAC.Theorem2A
end
