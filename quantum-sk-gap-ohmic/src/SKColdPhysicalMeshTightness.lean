module
public import SKColdPhysicalMeshMajorant

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Winding

/-- No input tail assumption: finite mass of the actual positive-half-line
density gives tails tending to zero on a single physical radius scale. -/
theorem exists_density_ray_tail (H : ℝ → ℝ≥0∞)
    (hfin : (∫⁻ x in Ici 0,H x) ≠ ∞) {ε : ℝ≥0∞} (hε : 0<ε) :
    ∃ R : ℝ, 0≤R ∧ (∫⁻ x in Ici R,H x)<ε := by
  let ν : Measure ℝ := volume.withDensity H
  let s : ℕ → Set ℝ := fun n => Ici (n:ℝ)
  have hm : Antitone s := fun m n hmn => Ici_subset_Ici.mpr (by exact_mod_cast hmn)
  have hc : (⋂ n,s n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact (not_le.mpr hn) ((Set.mem_iInter.mp hx) n)
  have hv (n : ℕ) : ν (s n) = ∫⁻ x in Ici (n:ℝ),H x :=
    withDensity_apply H measurableSet_Ici
  have h0 : ν (s 0) ≠ ∞ := by simpa only [hv,Nat.cast_zero] using hfin
  have ht := tendsto_measure_iInter_atTop (μ := ν)
    (fun _ => measurableSet_Ici.nullMeasurableSet) hm ⟨0,h0⟩
  rw [hc,measure_empty] at ht
  have he : ∀ᶠ n : ℕ in atTop, ν (s n)<ε := ht (gt_mem_nhds hε)
  obtain ⟨n,hn⟩ := he.exists
  exact ⟨n,by positivity,(hv n) ▸ hn⟩

theorem symmetricSample_uniform_tail (H : ℝ → ℝ≥0∞)
    (hH : AntitoneOn H (Ici 0)) (hfin : (∫⁻ x in Ici 0,H x) ≠ ∞)
    {ε : ℝ≥0∞} (hε : 0<ε) :
    ∃ R : ℝ, 0≤R ∧ ∀ h : ℝ, 0<h → h≤1 →
      tail h R (symmetricSample h H) ≤ ε := by
  have hε2 : 0<ε/2 := ENNReal.div_pos_iff.mpr ⟨hε.ne',by norm_num⟩
  obtain ⟨S,hS,hT⟩ := exists_density_ray_tail H hfin hε2
  refine ⟨S+1,by linarith,?_⟩
  intro h hh hh1
  refine (symmetricSample_tail (R := S+1) hh (by linarith) hH).trans ?_
  have hi : Ici (max 0 (S+1-h)) ⊆ Ici S := Ici_subset_Ici.mpr
    ((show S≤S+1-h by linarith).trans (le_max_right _ _))
  exact ((mul_le_mul_of_nonneg_left
    ((lintegral_mono_set hi).trans hT.le) zero_le)).trans_eq
      (by rw [mul_comm,ENNReal.div_mul_cancel (by norm_num) (by norm_num)])

theorem physical_input_uniform_tail {Γ : ℝ} (hΓ : 0<Γ) {K : ℝ → ℝ}
    (hI : Integrable K) (he : Function.Even K) (hn : ∀ t,0≤K t)
    (hm : AntitoneOn K (Ici (0:ℝ))) {ε : ℝ≥0∞} (hε : 0<ε) :
    ∃ R : ℝ, 0≤R ∧ ∀ h : ℝ, 0<h → h≤1 →
      tail h R (physicalFree Γ h)≤ε ∧ tail h R (physicalBath K h)≤ε := by
  obtain ⟨R,hR,hF⟩ := symmetricSample_uniform_tail (freeProfile Γ)
    ((freeProfile_anti hΓ).antitoneOn (Ici 0)) (by rw [halfFreeMass hΓ]; exact ENNReal.ofReal_ne_top) hε
  have hm' : AntitoneOn (ENNReal.ofReal ∘ K) (Ici (0:ℝ)) :=
    fun _ hx _ hy hxy => ENNReal.ofReal_le_ofReal (hm hx hy hxy)
  have hK : (∫⁻ x in Ici 0,(ENNReal.ofReal ∘ K) x)≠∞ := by
    change (∫⁻ x in Ici 0,ENNReal.ofReal (K x))≠∞
    rw [halfBathMass hI he hn]
    exact ENNReal.ofReal_ne_top
  obtain ⟨S,hS,hB⟩ := symmetricSample_uniform_tail _ hm' hK hε
  refine ⟨max R S,hR.trans (le_max_left _ _), fun h hp hh => ⟨?_,?_⟩⟩
  · exact (tail_mono_radius (le_max_left R S) _).trans (hF h hp hh)
  · exact (tail_mono_radius (le_max_right R S) _).trans (hB h hp hh)

end SKCold.Winding
end
#print axioms SKCold.Winding.symmetricSample_uniform_tail
#print axioms SKCold.Winding.physical_input_uniform_tail
