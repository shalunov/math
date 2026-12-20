module
public import SKRCommon

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}

def retainedMark (Γ : ℝ) (hb : 0 < β) (D : Kern) (w : GridSpace β) :=
  GridGood Γ hb w ∧ (∃! τ, FoldedLaw β (profile Γ hb w) τ) ∧
    D ∈ optimizerSet β (physicalF Γ β) 0 ∧ unitProfile Γ hb w =ᵐ[clock2] D ∧
    EqOn (cloneCanonicalLag Γ hb D) (profile Γ hb w) (Set.Icc 0 β)

variable {j : ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

theorem paired_mark (h : pairedAlong hg hb N i ρ ν j η) :
    ∀ᵐ x ∂η.toMeasure, retainedMark Γ hb (x.1.1 (j,j)) x.2 := by
  obtain ⟨⟨n,_⟩,e,_,s⟩ := h
  have k := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ e
    (continuous_snd : Continuous (Prod.snd : R102RetainedGrid β → GridSpace β))
  have l : GridLimit hg hb ν := by
    refine ⟨N,n,?_⟩
    have b : η.map (measurable_snd.aemeasurable :
        AEMeasurable Prod.snd η.toMeasure) = ν := ProbabilityMeasure.toMeasure_injective s
    rw [← b]
    exact k.congr fun m => r102_retained_pair_snd hg hb (i m) j
  have m : Measure.QuasiMeasurePreserving Prod.snd η.toMeasure ν.toMeasure :=
    ⟨measurable_snd,by rw [s]⟩
  filter_upwards [r102_retained_grid_hilbert_agreement hg hb N n i j e,
      m.ae (sampled_optimizer l)] with x r g
  obtain ⟨b,f,D,d,v⟩ := g
  have eq : x.1.1 (j,j) = D := Lp.ext (r.symm.trans v)
  exact ⟨b,f,eq.symm ▸ d,r,clone_canonical_lag_KMS hg hb r f.exists.choose_spec⟩

theorem retained_all_marks (h : retainedAlong hg hb N i ρ) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j : ℕ, ∃ w, retainedMark Γ hb (x.1 (j,j)) w := by
  apply ae_all_iff.mpr
  intro j
  obtain ⟨_,η,_,_,e,_⟩ := pair_retained h j
  have p := project_full η.toMeasure Prod.fst continuous_fst (paired_mark e)
  rw [e.2.2.1] at p
  filter_upwards [p] with x hx
  obtain ⟨y,rfl,a⟩ := hx
  exact ⟨y.2,a⟩

def retainedGood (Γ : ℝ) (hb : 0 < β) (ρ : ProbabilityMeasure CloneRetained) (x : CloneRetained) :=
  x ∈ ρ.toMeasure.support ∧
  (∀ a b : ℕ, a ≠ b → x.1 (a,b) = cloneStaticProjection hb (x.1 (a,b))) ∧
  (∀ a b : ℕ, cloneRetainedScalar hb x a b = cloneRetainedScalar hb x b a) ∧
  (∀ (m : ℕ) (r : Fin m → ℕ) (u b : Fin m → ℝ), (∀ j, u j ∈ Set.Icc (0:ℝ) (β/2)) →
    0 ≤ reflectPanelQuad b (cloneCanonicalReflectPanel Γ hb r u x)) ∧
  ∀ j : ℕ, (∃ w, retainedMark Γ hb (x.1 (j,j)) w) ∧
    0 ≤ cloneActualDualRadius hb x j ∧
    cloneActualDualRadius hb x j ≤ cloneCanonicalLag Γ hb (x.1 (j,j)) (β/2) ∧
    HankelPositive β (fun t => cloneCanonicalLag Γ hb (x.1 (j,j)) t - cloneActualDualRadius hb x j)

theorem retained_good (h : retainedAlong hg hb N i ρ) :
    ∀ᵐ x ∂ρ.toMeasure, retainedGood Γ hb ρ x := by
  filter_upwards [Measure.support_mem_ae,clone_retained_original_static hg hb N h.1 i ρ h.2,
    clone_original_retained_scalar_symmetry hg hb N i h.2,
    clone_original_canonical_reflection_all hg hb N h.1 i h.2,retained_all_marks h,
    clone_original_reflected_dual_radius_residual hg hb N h.1 i h.2] with x m t s v a d
  exact ⟨m,t,s,v,fun j => ⟨a j,d j⟩⟩

theorem grid_with_common_fiber (h : pairedAlong hg hb N i ρ ν j η)
    {A : CloneRetained → Prop} (a : ∀ᵐ x ∂ρ.toMeasure, A x) :
    ∀ᵐ w ∂ν.toMeasure, ∃ x, A x ∧ retainedGood Γ hb ρ x ∧ retainedMark Γ hb (x.1 (j,j)) w ∧
      cloneActualDualRadius hb x j ≤ profile Γ hb w (β/2) := by
  have m : Measure.QuasiMeasurePreserving Prod.fst η.toMeasure ρ.toMeasure :=
    ⟨measurable_fst,by rw [h.2.2.1]⟩
  have b := project_full η.toMeasure Prod.snd continuous_snd
    ((m.ae a).and ((m.ae (retained_good h.1)).and (paired_mark h)))
  rw [h.2.2.2] at b
  filter_upwards [b] with w k
  obtain ⟨y,rfl,r,s,v⟩ := k
  have e := (s.2.2.2.2 j).2.2.1
  exact ⟨y.1,r,s,v,e.trans_eq (v.2.2.2.2 (show β/2 ∈ Set.Icc 0 β from
    ⟨by positivity,by linarith⟩))⟩

-- REPORTS
end SK
end
end
#check SK.paired_mark
#print axioms SK.paired_mark
#check SK.retained_all_marks
#print axioms SK.retained_all_marks
#check SK.retained_good
#print axioms SK.retained_good
#check SK.grid_with_common_fiber
#print axioms SK.grid_with_common_fiber
