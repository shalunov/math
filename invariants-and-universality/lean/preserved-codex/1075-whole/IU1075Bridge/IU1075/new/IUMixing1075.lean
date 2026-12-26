import IUBernoulli1075
import Mathlib.Analysis.Normed.Group.Tannery

/-! Mixing on cylinders, extended to all Borel tests and to diagonal powers. -/
namespace IU1075.Mixing
open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology Classical Function
variable {I X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {A B : I → X → X} {C : Set (Set X)}

def Test (μ : Measure X) (A B : I → X → X) (s t : Set X) :=
  Tendsto (fun i => μ.real (A i ⁻¹' s ∩ B i ⁻¹' t)) cofinite (𝓝 (μ.real s * μ.real t))

omit [IsProbabilityMeasure μ] in
theorem swap {s t : Set X} (h : Test μ A B s t) : Test μ B A t s := by
  simpa only [Test,inter_comm,mul_comm] using h

theorem union_real (μ : Measure X) [IsProbabilityMeasure μ] {f : ℕ → Set X}
    (hd : Pairwise (Disjoint on f)) (hm : ∀ n, MeasurableSet (f n)) :
    μ.real (⋃ n, f n) = ∑' n, μ.real (f n) := by
  simp only [measureReal_def, measure_iUnion hd hm,
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top μ _)]

theorem extend (gen : MeasurableSpace.generateFrom C = ‹MeasurableSpace X›) (pi : IsPiSystem C)
    (ma : ∀ i, MeasurePreserving (A i) μ μ) (mb : ∀ i, MeasurePreserving (B i) μ μ)
    {s : Set X} (hs : MeasurableSet s) (h : ∀ t ∈ C, Test μ A B s t)
    (t : Set X) (ht : MeasurableSet t) : Test μ A B s t := by
  induction t, ht using MeasurableSpace.induction_on_inter gen.symm pi with
  | empty => simp [Test]; exact tendsto_const_nhds
  | basic t ht => exact h t ht
  | compl t mt ih =>
    have e (i : I) : μ.real (A i ⁻¹' s ∩ B i ⁻¹' tᶜ) =
        μ.real s - μ.real (A i ⁻¹' s ∩ B i ⁻¹' t) := by
      rw [show A i ⁻¹' s ∩ B i ⁻¹' tᶜ = A i ⁻¹' s \ (A i ⁻¹' s ∩ B i ⁻¹' t) by
        ext; simp, measureReal_sdiff inter_subset_left
          ((hs.preimage (ma i).measurable).inter (mt.preimage (mb i).measurable)),
        (ma i).measureReal_preimage hs.nullMeasurableSet]
    simp only [Test,e,measureReal_compl mt,probReal_univ,mul_sub,mul_one]
    exact tendsto_const_nhds.sub (show Tendsto _ _ _ from ih)
  | iUnion f hd hm ih =>
    have sum : Summable fun k => μ.real (f k) :=
      ENNReal.summable_toReal ((measure_iUnion hd hm).symm ▸ measure_ne_top μ _)
    have e (i : I) : μ.real (A i ⁻¹' s ∩ B i ⁻¹' (⋃ n, f n)) =
        ∑' n, μ.real (A i ⁻¹' s ∩ B i ⁻¹' f n) := by
      rw [preimage_iUnion,inter_iUnion]
      exact union_real μ (fun _ _ ne => ((hd ne).preimage _).mono
        inter_subset_right inter_subset_right) fun n =>
          (hs.preimage (ma i).measurable).inter ((hm n).preimage (mb i).measurable)
    simp only [Test,e,union_real μ hd hm,← tsum_mul_left]
    refine tendsto_tsum_of_dominated_convergence sum ih (Eventually.of_forall fun i k => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono inter_subset_right).trans_eq
      ((mb i).measureReal_preimage (hm k).nullMeasurableSet)

def Mix (μ : Measure X) (A : I → X → X) :=
  ∀ s t : Set X, MeasurableSet s → MeasurableSet t → Test μ (fun _ => id) A s t

theorem of_pi (gen : MeasurableSpace.generateFrom C = ‹MeasurableSpace X›) (pi : IsPiSystem C)
    (ma : ∀ i, MeasurePreserving (A i) μ μ)
    (h : ∀ s ∈ C, ∀ t ∈ C, Test μ (fun _ => id) A s t) : Mix μ A := by
  intro s t hs ht
  have mi : ∀ _ : I, MeasurePreserving id μ μ := fun _ => MeasurePreserving.id μ
  apply extend gen pi mi ma hs _ t ht
  intro v hv
  have mv : MeasurableSet v := gen ▸ MeasurableSpace.measurableSet_generateFrom hv
  exact swap (extend gen pi ma mi mv (fun _ hu => swap (h _ hu _ hv)) s hs)

theorem product {D : I → Y → Y} (ma : ∀ i, MeasurePreserving (A i) μ μ)
    (md : ∀ i, MeasurePreserving (D i) ν ν) (ha : Mix μ A) (hd : Mix ν D) :
    Mix (μ.prod ν) (fun i => Prod.map (A i) (D i)) := by
  apply of_pi generateFrom_prod isPiSystem_prod (fun i => (ma i).prod (md i))
  rintro _ ⟨a,ha',b,hb,rfl⟩ _ ⟨c,hc,d,hd',rfl⟩
  have p := (ha a c ha' hc).mul (hd b d hb hd')
  unfold Test
  simp only [preimage_id,preimage_prod_map_prod,prod_inter_prod,measureReal_prod_prod]
  rw [mul_mul_mul_comm]
  exact p

theorem zero_one [Infinite I] (mix : Mix μ A) {s : Set X} (ms : MeasurableSet s)
    (hi : ∀ i, A i ⁻¹' s =ᵐ[μ] s) (pos : μ s ≠ 0) : ∀ᵐ x ∂μ, x ∈ s := by
  have h : Tendsto (fun _ : I => μ.real s) cofinite (𝓝 (μ.real s * μ.real s)) := by
    apply (mix s s ms ms).congr'
    refine Eventually.of_forall fun i => ?_
    apply congrArg ENNReal.toReal
    exact measure_congr ((hi i).mono fun x hx => propext (by
      change (x ∈ s ∧ x ∈ A i ⁻¹' s) ↔ x ∈ s
      rw [show x ∈ A i ⁻¹' s ↔ x ∈ s from Iff.of_eq hx, and_self]))
  have e := tendsto_nhds_unique h tendsto_const_nhds
  have a : μ.real s = 1 := mul_left_cancel₀ (mt (measureReal_eq_zero_iff (measure_ne_top μ s)).mp pos)
    (e.trans (mul_one _).symm)
  rw [ae_iff, ← measureReal_eq_zero_iff]
  change μ.real sᶜ = 0
  rw [measureReal_compl ms,probReal_univ,a,sub_self]

open IU1075.Source InvariantsUniversality.JPCube

theorem bernoulli (r : Cantor) (φ : I → Λ r) (inj : Function.Injective φ) :
    Mix (law r) (fun i x => φ i • x) := by
  apply of_pi (μ := law r) (generateFrom_measurableCylinders
    (α := fun _ : Λ r => unitInterval)) isPiSystem_measurableCylinders
    (fun i => measurePreserving_smul (φ i) (law r))
  intro s hs t ht
  obtain ⟨U,S,mS,rfl⟩ := (mem_measurableCylinders s).mp hs
  obtain ⟨V,T,mT,rfl⟩ := (mem_measurableCylinders t).mp ht
  have avoid : ∀ᶠ i in (cofinite : Filter I), ∀ u ∈ U, ∀ v ∈ V, φ i ≠ v * u⁻¹ := by
    refine (eventually_all_finset _).mpr fun u _ => (eventually_all_finset _).mpr fun v _ => ?_
    exact ((finite_singleton (v * u⁻¹)).preimage inj.injOn).eventually_cofinite_notMem
  apply tendsto_const_nhds.congr'
  filter_upwards [avoid] with i hi
  let W := V.image (fun v => (φ i)⁻¹ * v)
  have dis : Disjoint U W := by
    refine Finset.disjoint_left.mpr fun u hu hu' => ?_
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hu'
    exact hi u hu v hv ((eq_mul_inv_iff_mul_eq).mpr (inv_mul_eq_iff_eq_mul.mp eq).symm)
  let p : ↥V → ↥W := fun v => ⟨(φ i)⁻¹ * v.val, Finset.mem_image_of_mem _ v.property⟩
  let d : (↥W → unitInterval) → ↥V → unitInterval := fun z v => z (p v)
  have md : Measurable d := measurable_pi_iff.mpr fun v => measurable_pi_apply (p v)
  have ind : iIndepFun (fun j (x : Ω r) => x j) (law r) :=
    iIndepFun_infinitePi (P := fun _ : Λ r => (volume : Measure unitInterval))
      (X := fun _ z => z) (fun _ => measurable_id)
  have hit := (ind.indepFun_finset U W dis measurable_pi_apply).measure_inter_preimage_eq_mul
    S (d ⁻¹' T) mS (mT.preimage md)
  change (law r).real (cylinder U S) * (law r).real (cylinder V T) =
    (law r).real (cylinder U S ∩ (fun x : Ω r => φ i • x) ⁻¹' cylinder V T)
  unfold Measure.real
  have m := (measurePreserving_smul (φ i) (law r)).measure_preimage
    mT.cylinder.nullMeasurableSet
  rw [← m,← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal hit.symm

end IU1075.Mixing
