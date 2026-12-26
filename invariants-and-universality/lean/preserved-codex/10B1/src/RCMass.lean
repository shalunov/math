import RCBase
open Set Function Filter MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.GregoryFragment (ValueList EnumerationTest)
open InvariantsUniversality.HomogeneousHost
open EastonGround
noncomputable section
namespace InvariantsUniversality.RandomCollapse10B1

variable (ρ : Measure Cantor) [IsProbabilityMeasure ρ] (φ : ℕ → Branch)


/-- Every ordinary partial Borel bijection can be supplied as a branch.
No choice of behavior off the domain or range is required of the input. -/
theorem branch_of_measurableEquiv {D R : Set Cantor} (d : MeasurableSet D) (r : MeasurableSet R)
    (e : D ≃ᵐ R) :
    ∃ b : Branch, b.e.source = D ∧ b.e.target = R ∧
      (∀ x : D, b.e x = (e x).val) ∧ (∀ y : R, b.e.symm y = (e.symm y).val) := by
  obtain ⟨f,mf,hf⟩ := (MeasurableEmbedding.subtype_coe d).exists_measurable_extend
    (measurable_subtype_coe.comp e.measurable) fun _ => inferInstance
  obtain ⟨g,mg,hg⟩ := (MeasurableEmbedding.subtype_coe r).exists_measurable_extend
    (measurable_subtype_coe.comp e.symm.measurable) fun _ => inferInstance
  have F (t : D) : f t = (e t).val := congrFun hf t
  have G (t : R) : g t = (e.symm t).val := congrFun hg t
  let u : PartialEquiv Cantor Cantor := {
    toFun := f
    invFun := g
    source := D
    target := R
    map_source' := fun x hx => (F ⟨x,hx⟩).symm ▸ (e ⟨x,hx⟩).property
    map_target' := fun x hx => (G ⟨x,hx⟩).symm ▸ (e.symm ⟨x,hx⟩).property
    left_inv' := fun x hx => (congrArg g (F ⟨x,hx⟩)).trans
      ((G (e ⟨x,hx⟩)).trans (congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)))
    right_inv' := fun x hx => (congrArg f (G ⟨x,hx⟩)).trans
      ((F (e.symm ⟨x,hx⟩)).trans (congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩))) }
  exact ⟨⟨u,d,r,mf,mg⟩,rfl,rfl,F,G⟩

omit [IsProbabilityMeasure ρ] in
theorem component_congr {b c : Branch} (h : b.e.source = c.e.source)
    (e : EqOn b.e c.e b.e.source) : component ρ b = component ρ c := by
  unfold component
  rw [← h]
  exact Measure.map_congr (by filter_upwards [ae_restrict_mem b.dom] with x hx; exact e hx)

instance component_finite (b : Branch) : IsFiniteMeasure (component ρ b) := by
  unfold component
  infer_instance

omit [IsProbabilityMeasure ρ] in
theorem branch_mass (b : Branch) {A : Set Cantor} (h : MeasurableSet A) :
    component ρ b A = ρ (b.e ⁻¹' A ∩ b.e.source) := by
  rw [component,Measure.map_apply b.fwd h,Measure.restrict_apply (h.preimage b.fwd)]

theorem mix_finite : mix ρ φ univ ≠ ∞ := by
  rw [mix,Measure.sum_apply _ MeasurableSet.univ]
  have t : (∑' n, weight n) = 1 := by
    simp_rw [weight,pow_succ]
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two,ENNReal.mul_inv_cancel] <;> simp
  refine ne_top_of_le_ne_top (t ▸ ENNReal.one_ne_top : (∑' n, weight n) ≠ ∞)
    (ENNReal.tsum_le_tsum fun n => ?_)
  rw [Measure.smul_apply,smul_eq_mul,branch_mass _ _ .univ]
  exact mul_le_of_le_one_right zero_le prob_le_one

omit [IsProbabilityMeasure ρ] in
theorem mix_null {A : Set Cantor} :
    mix ρ φ A = 0 ↔ ∀ n, component ρ (φ n) A = 0 := by
  simp [mix,Measure.sum_apply_eq_zero,Measure.smul_apply,weight]

variable (hid : ∃ n, (φ n).e.source = univ ∧ ∀ a, (φ n).e a = a)
include hid

theorem mix_pos : mix ρ φ univ ≠ 0 := by
  rintro h
  obtain ⟨n,hn,_⟩ := hid
  have e := (mix_null ρ φ).mp h n
  rw [branch_mass _ _ .univ,hn,preimage_univ,inter_univ,measure_univ] at e
  exact one_ne_zero e

theorem xi_prob : IsProbabilityMeasure (xi ρ φ) := by
  constructor
  rw [xi,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel (mix_pos ρ φ hid) (mix_finite ρ φ)]

omit hid in
theorem xi_null {A : Set Cantor} :
    xi ρ φ A = 0 ↔ ∀ n, component ρ (φ n) A = 0 := by
  rw [xi,Measure.smul_apply,smul_eq_mul,mul_eq_zero,or_iff_right
    (ENNReal.inv_ne_zero.mpr (mix_finite ρ φ)), mix_null]

omit hid [IsProbabilityMeasure ρ] in
theorem branch_inv_null (b : Branch) {A : Set Cantor} (m : MeasurableSet A) (h : ρ A = 0) :
    component ρ b (b.e.symm ⁻¹' A) = 0 := by
  rw [branch_mass _ _ (m.preimage b.inv)]
  apply measure_mono_null _ h
  intro r hr
  change b.e.symm (b.e r) ∈ A ∧ r ∈ b.e.source at hr
  rw [b.e.left_inv hr.2] at hr
  exact hr.1

omit hid [IsProbabilityMeasure ρ] in
theorem branch_ran (b : Branch) : component ρ b b.e.targetᶜ = 0 := by
  rw [branch_mass _ _ b.ran.compl,show b.e ⁻¹' b.e.targetᶜ ∩ b.e.source = ∅ from
    eq_empty_of_forall_notMem fun _ hr => hr.1 (b.e.map_source hr.2),measure_empty]

omit hid in
theorem xi_diffuse [NullSingletonClass ρ] : NullSingletonClass (xi ρ φ) := by
  constructor
  intro r
  apply (xi_null ρ φ).mpr
  intro n
  let b := φ n
  rw [branch_mass _ _ (measurableSet_singleton _)]
  apply measure_mono_null _ (measure_singleton (μ := ρ) (b.e.symm r))
  rintro t ⟨ht,hd⟩
  change b.e t = r at ht
  exact (b.e.left_inv hd).symm.trans (congrArg b.e.symm ht)

def region (n : ℕ) : Set Cantor :=
  {r | (component ρ (φ n)).rnDeriv (xi ρ φ) r ≠ 0} ∩ (φ n).e.target

omit hid [IsProbabilityMeasure ρ] in
theorem region_meas (n : ℕ) : MeasurableSet (region ρ φ n) :=
  (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) measurable_const).compl.inter (φ n).ran

theorem region_null (n : ℕ) (A : Set Cantor) :
    component ρ (φ n) A = 0 ↔ xi ρ φ (region ρ φ n ∩ A) = 0 := by
  let μ := component ρ (φ n)
  let ν := xi ρ φ
  have hμ : IsFiniteMeasure μ := component_finite ρ (φ n)
  have hν : IsProbabilityMeasure ν := xi_prob ρ φ hid
  have hD : μ.HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have ac : μ ≪ ν := fun _ h => (xi_null ρ φ).mp h n
  have e : μ A = μ ((φ n).e.target ∩ A) := by
    rw [inter_comm]
    exact (measure_inter_conull (s := A) (branch_ran ρ (φ n))).symm
  change μ A = 0 ↔ ν (({r | μ.rnDeriv ν r ≠ 0} ∩ (φ n).e.target) ∩ A) = 0
  rw [e,inter_assoc,← withDensity_apply_eq_zero (Measure.measurable_rnDeriv μ ν),
    Measure.withDensity_rnDeriv_eq μ ν ac]

theorem region_full : xi ρ φ (⋃ n, region ρ φ n)ᶜ = 0 := by
  refine (xi_null ρ φ).mpr fun n => (region_null ρ φ hid n _).mpr ?_
  rw [disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left
    (subset_iUnion (region ρ φ) n)),measure_empty]
end InvariantsUniversality.RandomCollapse10B1
