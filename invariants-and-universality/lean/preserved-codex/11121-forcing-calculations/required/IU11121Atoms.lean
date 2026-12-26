import IU11121NullIdeal

/-! Observable obstruction to existence and density. A single measurable
event works for all deterministic laws dominated by the given joint law. -/
open Set MeasureTheory ProbabilityTheory Function Filter
namespace IU11121.Colored
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]

def diffuse (Q : Kernel X Y) : Set (X × Y) := {z | Q z.1 {z.2} = 0}

theorem diffuse_measurable (Q : Kernel X Y) [IsMarkovKernel Q] :
    MeasurableSet (diffuse Q) := by
  let D : Set ((X × Y) × Y) := {w | w.2 = w.1.2}
  have md : MeasurableSet D :=
    measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)
  let L : Kernel (X × Y) Y := Q.comap (Prod.fst : X × Y → X) measurable_fst
  have h := Kernel.measurable_kernel_prodMk_left (κ := L) md
  exact h (measurableSet_singleton 0)

theorem selector_constraint (μ : Measure X) [IsProbabilityMeasure μ]
    (Q : Kernel X Y) [IsMarkovKernel Q] (g : X → Y) (mg : Measurable g)
    (hac : (μ.map fun x => (x,g x)) ≪ μ ⊗ₘ Q) :
    (μ.map fun x => (x,g x)) (diffuse Q) = 0 ∧
      (∀ᵐ x ∂μ, ∃ y, Q x {y} ≠ 0) := by
  let A := {z : X × Y | z.2 = g z.1} ∩ diffuse Q
  have ma : MeasurableSet A :=
    (measurableSet_eq_fun measurable_snd (mg.comp measurable_fst)).inter (diffuse_measurable Q)
  have zero (x : X) : Q x (Prod.mk x ⁻¹' A) = 0 := by
    by_cases h : Q x {g x} = 0
    · exact measure_mono_null (fun y (hy : y = g x ∧ Q x {y} = 0) => hy.1) h
    · have he : Prod.mk x ⁻¹' A = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro y ⟨(hy : y = g x),hn⟩
        exact h (hy ▸ (show Q x {y} = 0 from hn))
      rw [he,measure_empty]
  have n : (μ ⊗ₘ Q) A = 0 := by
    rw [Measure.compProd_apply ma, lintegral_eq_zero_iff
      (Kernel.measurable_kernel_prodMk_left ma)]
    exact Eventually.of_forall zero
  have v := hac n
  have m : Measurable (fun x => (x,g x)) := measurable_id.prodMk mg
  rw [Measure.map_apply m ma] at v
  have eq : (fun x => (x,g x)) ⁻¹' A = {x | Q x {g x} = 0} := by
    ext x
    exact ⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩
  rw [eq] at v
  constructor
  · rw [Measure.map_apply m (diffuse_measurable Q)]
    exact v
  · apply ae_iff.mpr
    exact measure_mono_null (fun x hx => Classical.byContradiction
      (fun h => hx ⟨g x,h⟩)) v

def AtomicAE (μ : Measure X) (Q : Kernel X Y) : Prop :=
  ∀ᵐ x ∂μ, ∃ A : Set Y, A.Countable ∧ Q x A = 1

theorem pure_of_no_diffuse (μ : Measure X) [IsProbabilityMeasure μ]
    (Q : Kernel X Y) [IsMarkovKernel Q] (h : (μ ⊗ₘ Q) (diffuse Q) = 0) :
    AtomicAE μ Q := by
  have hl := (active_iff Q μ (diffuse_measurable Q)).mp h
  have hp : ∀ᵐ x ∂μ, Q x (Prod.mk x ⁻¹' diffuse Q) = 0 := ae_iff.mpr hl
  filter_upwards [hp] with x hx
  let S := Prod.mk x ⁻¹' diffuse Q
  have mS : MeasurableSet S := measurable_prodMk_left (diffuse_measurable Q)
  refine ⟨Sᶜ, ?_, ?_⟩
  · have hc := Measure.countable_meas_level_set_pos (μ := Q x) measurable_id
    exact hc.mono fun y hy => pos_iff_ne_zero.mpr (show Q x {y} ≠ 0 from hy)
  · change Q x S = 0 at hx
    rw [measure_compl mS (measure_ne_top _ _), hx, tsub_zero,measure_univ]

/-- The indicator version of sup-measurability on the specified probability space. -/
def SupRegular (μ : Measure X) : Prop :=
  ∀ A : Set (X × X),
    (∀ g : X → X, AEMeasurable g μ →
      NullMeasurableSet {x | (x, g x) ∈ A} μ) → NullMeasurableSet A (μ.prod μ)

theorem horizontal (μ : Measure X) [IsProbabilityMeasure μ] (reg : SupRegular μ)
    (A : Set (X × X)) (tr : ∀ g : X → X, Measurable g → μ {x | (x, g x) ∈ A} = 0) :
    (μ.prod μ) A = 0 := by
  have ma : NullMeasurableSet A (μ.prod μ) := by
    apply reg
    intro g mg
    apply NullMeasurableSet.of_null
    have hn : ∀ᵐ x ∂μ, (x, g x) ∉ A := by
      have hu := ae_iff.mpr (show μ {x | ¬ (x, mg.mk g x) ∉ A} = 0 by
        simpa only [not_not] using tr (mg.mk g) mg.measurable_mk)
      filter_upwards [hu,mg.ae_eq_mk] with x hx eq
      exact fun h => hx (eq ▸ h)
    simpa only [not_not] using ae_iff.mp hn
  obtain ⟨B,sub,mb,e⟩ := ma.exists_measurable_subset_ae_eq
  rw [← measure_congr e, Measure.prod_apply_symm mb]
  have zero (y : X) : μ ((fun x => (x,y)) ⁻¹' B) = 0 :=
    measure_mono_null (preimage_mono sub) (tr (fun _ => y) measurable_const)
  simp only [zero,lintegral_zero]

#print axioms selector_constraint
#print axioms pure_of_no_diffuse
#print axioms horizontal
end IU11121.Colored
