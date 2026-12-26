import IU1077Algebra
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open scoped Classical Pointwise ENNReal symmDiff
namespace IU1077
noncomputable section
open Function MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
variable {G K : Type} [Group G] [Group K]

def half : unitInterval := ⟨1 / 2,by constructor <;> norm_num⟩
def coin := bernoulliMeasure true false half
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

def fair (G : Type) := Measure.infinitePi (fun _ : G => coin)
instance (G : Type) : IsProbabilityMeasure (fair G) := by unfold fair; infer_instance

theorem equal_coin (a : Bool) : coin {a} = unitInterval.toNNReal half := by
  have h : unitInterval.symm half = half := by
    apply Subtype.ext
    change (1 : ℝ) - 1 / 2 = 1 / 2
    norm_num
  cases a <;> simp [coin,h]

instance (G : Type) [Infinite G] [Countable G] : NullSingletonClass (fair G) where
  measure_singleton x := by
    by_contra hx
    have : Infinite (G → Bool) := Infinite.of_injective
      (fun g : G => fun a => decide (a = g)) (by
        intro a b h
        have hh := congrFun h a
        simpa using hh.symm)
    apply measure_ne_top (fair G) univ
    apply Set.infinite_univ.meas_eq_top
    refine ⟨fair G {x},hx,fun y _ => ?_⟩
    simp only [fair,Measure.infinitePi_singleton,equal_coin,le_refl]

theorem shift_measurable (g : G) : Measurable (shift g) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (g⁻¹ * i)

theorem shift_preserving (g : G) : MeasurePreserving (shift g) (fair G) (fair G) :=
  ⟨shift_measurable g, Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : G => coin) (show Injective (g⁻¹ * ·) from fun _ _ => mul_left_cancel)⟩

/-- Disjoint translates of a finite set of coordinates exist in any infinite subgroup. -/
theorem separate_coordinates (H : Subgroup G) [Infinite H] (s : Finset G) :
    ∃ g ∈ H, Disjoint s (s.image (g⁻¹ * ·)) := by
  have hi : (H : Set G).Infinite := infinite_coe_iff.mp inferInstance
  obtain ⟨g,hg,hout⟩ := hi.exists_notMem_finite
    (s.finite_toSet.image2 (fun a b => a * b⁻¹) s.finite_toSet)
  refine ⟨g,hg,Finset.disjoint_left.mpr ?_⟩
  intro a ha h
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
  exact hout ⟨b,hb,_,ha,by simp⟩

theorem cylinder_independent (g : G) (s : Finset G)
    (h : Disjoint s (s.image (g⁻¹ * ·))) (B : Set (s → Bool)) (hB : MeasurableSet B) :
    let C := cylinder (α := fun _ : G => Bool) s B
    fair G (C ∩ shift g ⁻¹' Cᶜ) = fair G C * fair G Cᶜ := by
  let t := s.image (g⁻¹ * ·)
  let r (v : t → Bool) (a : s) := v ⟨g⁻¹ * a.val,Finset.mem_image_of_mem _ a.property⟩
  have mr : Measurable r := measurable_pi_iff.mpr fun a => measurable_pi_apply _
  have hi : iIndepFun (fun (i : G) (x : G → Bool) => x i) (fair G) :=
    iIndepFun_infinitePi (P := fun _ : G => coin) (X := fun _ x => x)
      (fun _ => measurable_id)
  have hst := hi.indepFun_finset s t h (fun i => measurable_pi_apply i)
  dsimp only
  rw [← (shift_preserving g).measure_preimage (hB.cylinder s).compl.nullMeasurableSet]
  exact hst.measure_inter_preimage_eq_mul B (r ⁻¹' Bᶜ) hB (mr hB.compl)

omit [Group G] in
theorem close_cylinder (A : Set (G → Bool)) (ha : MeasurableSet A) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Finset G) (B : Set (s → Bool)), MeasurableSet B ∧
      (fair G).real ((cylinder (α := fun _ : G => Bool) s B) ∆ A) < ε := by
  have h := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := fair G) (isSetRing_measurableCylinders (α := fun _ : G => Bool))
    ⟨{univ},countable_singleton _,singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _),by simp⟩
    generateFrom_measurableCylinders.symm ha (ENNReal.ofReal_pos.mpr he)
  obtain ⟨C,hC,hw⟩ := h
  obtain ⟨s,B,hB,rfl⟩ := (mem_measurableCylinders _).mp hC
  refine ⟨s,B,hB,?_⟩
  simpa only [measureReal_def,ENNReal.toReal_ofReal he.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hw

/-- Ergodicity, including the a.e.-invariant case needed after a measurable transfer. -/
theorem ergodic_shift (H : Subgroup G) [Infinite H] (A : Set (G → Bool))
    (ha : MeasurableSet A) (hi : ∀ g ∈ H, ∀ᵐ x ∂fair G, x ∈ A ↔ shift g x ∈ A) :
    fair G A = 0 ∨ fair G Aᶜ = 0 := by
  by_contra! hp
  let μ := fair G
  have pa : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg
    (Ne.symm (mt (measureReal_eq_zero_iff (measure_ne_top μ A)).mp hp.1))
  have pb : 0 < μ.real Aᶜ := lt_of_le_of_ne measureReal_nonneg
    (Ne.symm (mt (measureReal_eq_zero_iff (measure_ne_top μ Aᶜ)).mp hp.2))
  let ε := min (μ.real A / 2) (min (μ.real Aᶜ / 2) (μ.real A * μ.real Aᶜ / 10))
  have he : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by nlinarith))
  obtain ⟨s,B,hB,hε⟩ := close_cylinder A ha he
  let C := cylinder (α := fun _ : G => Bool) s B
  have mc : MeasurableSet C := hB.cylinder s
  change μ.real (C ∆ A) < ε at hε
  obtain ⟨g,hg,hs⟩ := separate_coordinates H s
  have hu : (C ∩ shift g ⁻¹' Cᶜ) ≤ᵐ[μ] ((C ∆ A) ∪ (shift g ⁻¹' (C ∆ A))) := by
    filter_upwards [hi g hg] with x hx
    intro h
    by_cases hxa : x ∈ A
    · exact Or.inr (mem_symmDiff.mpr (Or.inr ⟨hx.mp hxa,h.2⟩))
    exact Or.inl (mem_symmDiff.mpr (Or.inl ⟨h.1,hxa⟩))
  have hb : μ.real C * μ.real Cᶜ ≤ μ.real (C ∆ A) + μ.real (C ∆ A) := by
    have hle := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hu)).trans
      (measureReal_union_le _ _)
    rw [(shift_preserving g).measureReal_preimage (mc.symmDiff ha).nullMeasurableSet] at hle
    have hid : μ (C ∩ shift g ⁻¹' Cᶜ) = μ C * μ Cᶜ := cylinder_independent g s hs B hB
    rw [hid,ENNReal.toReal_mul] at hle
    exact hle
  have ha' := abs_le.mp (abs_measureReal_sub_le_measureReal_symmDiff
    (μ := μ) mc.nullMeasurableSet ha.nullMeasurableSet)
  have h1 : μ.real A / 2 ≤ μ.real C := by linarith [show ε ≤ μ.real A / 2 from min_le_left _ _]
  have h2 : μ.real Aᶜ / 2 ≤ μ.real Cᶜ := by
    have hx : ε ≤ μ.real Aᶜ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [measureReal_compl (μ := μ) ha, measureReal_compl (μ := μ) mc]
  have h3 : ε ≤ μ.real A * μ.real Aᶜ / 10 := (min_le_right _ _).trans (min_le_right _ _)
  nlinarith [mul_le_mul h1 h2 (by linarith) (by linarith)]

end
end IU1077
