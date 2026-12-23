module
public import SharpRepairBandPreservingStep
import all SharpRepairParametricBorelAccount
public import Mathlib.MeasureTheory.Measure.SubFinite
import all SharpRepairPhysicalAccount
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.SharpRepair

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem strip_cover_bounds_plan (π : Measure (X × Y))
    (α : Measure X) (β : Measure Y) (U : Set X) (V : Set Y)
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hX : π.fst ≤ α) (hY : π.snd ≤ β)
    (hCover : ∀ᵐ z ∂π, z.1 ∈ U ∨ z.2 ∈ V) :
    π univ ≤ α U + β V := by
  let P : Set (X × Y) := Prod.fst ⁻¹' U
  let Q : Set (X × Y) := Prod.snd ⁻¹' V
  have hP : MeasurableSet P := measurable_fst hU
  have hQ : MeasurableSet Q := measurable_snd hV
  have he : π (P ∪ Q) = π univ := measure_congr
    (Filter.eventuallyEqSet_univ.2 hCover)
  rw [← he]
  calc
    _ ≤ π P + π Q := measure_union_le _ _
    _ = π.fst U + π.snd V := by
      rw [Measure.fst_apply hU,Measure.snd_apply hV]
    _ ≤ _ := add_le_add (hX U) (hY V)

theorem reachable_strip_exact_cost (π C : Measure (X × Y)) [IsFiniteMeasure π]
    (α : Measure X) (β : Measure Y) (U : Set X) (V : Set Y)
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hX : π.fst ≤ α) (hY : π.snd ≤ β) (hπ : π ≪ C)
    (hForward : ∀ᵐ z ∂C, z.1 ∈ U → z.2 ∈ V)
    (hBackward : ∀ᵐ z ∂π, z.2 ∈ V → z.1 ∈ U)
    (hLeft : (α-π.fst) Uᶜ = 0) (hRight : (β-π.snd) V = 0) :
    (∀ᵐ z ∂C, z.1 ∈ Uᶜ ∨ z.2 ∈ V) ∧ α Uᶜ + β V = π univ := by
  classical
  refine ⟨hForward.mono (fun z hz => (by by_cases hh : z.1 ∈ U; exact Or.inr (hz hh); exact Or.inl hh)),?_⟩
  have ha : α Uᶜ = π.fst Uᶜ := by
    have he := congrArg (fun μ : Measure X => μ Uᶜ) (Measure.sub_add_cancel_of_le hX)
    simpa only [Measure.add_apply, hLeft,zero_add] using he.symm
  have hb : β V = π.snd V := by
    have he := congrArg (fun μ : Measure Y => μ V) (Measure.sub_add_cancel_of_le hY)
    simpa only [Measure.add_apply, hRight,zero_add] using he.symm
  have hp : π.snd V = π.fst U := by
    rw [Measure.fst_apply hU,Measure.snd_apply hV]
    apply measure_congr
    filter_upwards [hπ.ae_le hForward,hBackward] with z hf hb
    exact propext ⟨hb,hf⟩
  rw [ha,hb,hp,add_comm,measure_add_measure_compl hU,Measure.fst_univ]

#print axioms strip_cover_bounds_plan
#print axioms reachable_strip_exact_cost

section ParametricCarriers
variable {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    [MeasurableSpace.CountableOrCountablyGenerated A Z]

/-- A measurable family of positive-density carriers against a fixed or
moving reference, with the actual pointwise measure-class invariant. -/
theorem exists_borel_positive_carrier (q r : Kernel A Z)
    [IsFiniteKernel q] [IsFiniteKernel r] (hqr : ∀ a, q a ≪ r a) :
    ∃ U : Set (A × Z), MeasurableSet U ∧ ∀ a,
      let Uₐ := (fun z => (a,z)) ⁻¹' U
      q a ≪ (r a).restrict Uₐ ∧ (r a).restrict Uₐ ≪ q a := by
  let G := taggedPositiveBank q r
  let _ : IsFiniteKernel G := taggedPositiveBankFinite q r
  let f (w : A × Z) := G.condKernel w {false}
  have hf : Measurable f := G.condKernel.measurable_coe (measurableSet_singleton false)
  let U := {w | f w ≠ 0}
  refine ⟨U,(hf (measurableSet_singleton _)).compl,fun a => ?_⟩
  let V := (fun z => (a,z)) ⁻¹' U
  let g (z : Z) := f (a,z)
  have hg : Measurable g := hf.comp measurable_prodMk_left
  have hV : MeasurableSet V := (hg (measurableSet_singleton _)).compl
  have hq : (G.fst a).withDensity g = q a := condTaggedDensityLeft q r a
  have hr : (G.fst a).withDensity (fun z => G.condKernel (a,z) {true}) = r a :=
    condTaggedDensityRight q r a
  have hEq (s : Set Z) : q a s = 0 ↔ ((G.fst a).restrict V) s = 0 := by
    have he := ae_withDensity_iff_ae_restrict (p:=fun z => z ∉ s) hg (μ:=G.fst a)
    rw [ae_iff,ae_iff,hq] at he
    simpa only [not_not,Set.ofPred_mem_eq,V,U,g,Set.preimage_ofPred_eq] using he
  have hrv : (r a).restrict V ≪ (G.fst a).restrict V :=
    (hr ▸ withDensity_absolutelyContinuous _ _).restrict V
  have hqa : ∀ᵐ z ∂q a, z ∈ V := by
    rw [← hq]
    apply (ae_withDensity_iff_ae_restrict hg).mpr
    exact ae_restrict_mem hV
  constructor
  · have h := (hqr a).restrict V
    rw [Measure.restrict_eq_self_of_ae_mem hqa] at h
    exact h
  · exact Measure.AbsolutelyContinuous.mk (fun t _ ht => hrv ((hEq t).1 ht))

end ParametricCarriers
#print axioms exists_borel_positive_carrier


section ParametricStripReach
variable {A : Type*} [MeasurableSpace A]
    [MeasurableSpace.CountableOrCountablyGenerated A X]
    [MeasurableSpace.CountableOrCountablyGenerated A Y]

noncomputable def restrictByMovingSet {Z : Type*} [MeasurableSpace Z]
    (κ : Kernel A Z) [IsSFiniteKernel κ] (U : Set (A × Z)) (hU : MeasurableSet U) :
    Kernel A Z :=
  physicalKernelDensity κ (U.indicator (fun _ => 1)) (measurable_const.indicator hU)

theorem restrictByMovingSet_apply {Z : Type*} [MeasurableSpace Z]
    (κ : Kernel A Z) [IsSFiniteKernel κ] (U : Set (A × Z)) (hU : MeasurableSet U) (a : A) :
    restrictByMovingSet κ U hU a = (κ a).restrict ((fun z => (a,z)) ⁻¹' U) := by
  rw [restrictByMovingSet,physicalKernelDensity_apply]
  have he : (fun z : Z => U.indicator (fun _ => (1 : ℝ≥0∞)) (a,z)) =
      ((fun z : Z => (a,z)) ⁻¹' U).indicator (fun _ => 1) := rfl
  rw [he]
  exact withDensity_indicator_one (measurable_prodMk_left hU)

instance restrictByMovingSet_isFinite {Z : Type*} [MeasurableSpace Z]
    (κ : Kernel A Z) [IsFiniteKernel κ] (U : Set (A × Z)) (hU : MeasurableSet U) :
    IsFiniteKernel (restrictByMovingSet κ U hU) :=
  isFiniteKernel_of_le (κ:=restrictByMovingSet κ U hU) (ν:=κ)
    (fun a => by rw [restrictByMovingSet_apply]; exact Measure.restrict_le_self)

structure StripEdgeRead (B : Type*) [MeasurableSpace B] (μ : Kernel A B) where
  region : Set (A × B)
  measurable_region : MeasurableSet region
  value : Kernel A B
  finite : IsFiniteKernel value
  exact_ac : ∀ a,
     let U := (fun z => (a,z)) ⁻¹' region
     value a ≪ (μ a).restrict U ∧ (μ a).restrict U ≪ value a

private noncomputable def stripEdgeRead {B : Type*} [MeasurableSpace B]
    [MeasurableSpace.CountableOrCountablyGenerated A B] (q r : Kernel A B)
    [IsFiniteKernel q] [IsFiniteKernel r] (hqr : ∀ a, q a ≪ r a) : StripEdgeRead B r :=
  let h := exists_borel_positive_carrier q r hqr
  ⟨h.choose,h.choose_spec.1,q,inferInstance,h.choose_spec.2⟩

private theorem stripEdge_support {B : Type*} [MeasurableSpace B] {μ : Kernel A B}
    (s : StripEdgeRead B μ) (a : A) : ∀ᵐ z ∂s.value a, (a,z) ∈ s.region :=
  (s.exact_ac a).1.ae_le (ae_restrict_mem (measurable_prodMk_left s.measurable_region))

private def movingFirst (a : A × (X × Y)) : A × X := (a.1,a.2.1)
private def movingSecond (a : A × (X × Y)) : A × Y := (a.1,a.2.2)
omit [MeasurableSpace.CountableOrCountablyGenerated A X] [MeasurableSpace.CountableOrCountablyGenerated A Y] in
private theorem measurable_movingFirst : Measurable (movingFirst (A:=A) (X:=X) (Y:=Y)) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)
omit [MeasurableSpace.CountableOrCountablyGenerated A X] [MeasurableSpace.CountableOrCountablyGenerated A Y] in
private theorem measurable_movingSecond : Measurable (movingSecond (A:=A) (X:=X) (Y:=Y)) :=
  measurable_fst.prodMk (measurable_snd.comp measurable_snd)

noncomputable def forwardStripStep (C : Kernel A (X × Y)) [IsFiniteKernel C]
    (ry : Kernel A Y) [IsFiniteKernel ry] (hCy : ∀ a, (C a).snd ≪ ry a)
    (U : Set (A × X)) (hU : MeasurableSet U) : StripEdgeRead Y ry := by
  let C' := restrictByMovingSet C (movingFirst ⁻¹' U) (measurable_movingFirst hU)
  apply stripEdgeRead C'.snd ry
  intro a
  rw [Kernel.snd_apply,restrictByMovingSet_apply]
  exact (Measure.absolutelyContinuous_of_le (Measure.snd_mono Measure.restrict_le_self)).trans (hCy a)

noncomputable def backwardStripStep (π : Kernel A (X × Y)) [IsFiniteKernel π]
    (rx : Kernel A X) [IsFiniteKernel rx] (hπx : ∀ a, (π a).fst ≪ rx a)
    (V : Set (A × Y)) (hV : MeasurableSet V) : StripEdgeRead X rx := by
  let P := restrictByMovingSet π (movingSecond ⁻¹' V) (measurable_movingSecond hV)
  apply stripEdgeRead P.fst rx
  intro a
  rw [Kernel.fst_apply,restrictByMovingSet_apply]
  exact (Measure.absolutelyContinuous_of_le (Measure.fst_mono Measure.restrict_le_self)).trans (hπx a)

omit [MeasurableSpace.CountableOrCountablyGenerated A X] in
private theorem ae_forwardStripStep (C : Kernel A (X × Y)) [IsFiniteKernel C]
    (ry : Kernel A Y) [IsFiniteKernel ry] (hCy : ∀ a, (C a).snd ≪ ry a)
    (U : Set (A × X)) (hU : MeasurableSet U) (a : A) :
    ∀ᵐ z ∂C a, (a,z.1) ∈ U → (a,z.2) ∈ (forwardStripStep C ry hCy U hU).region := by
  let q := forwardStripStep C ry hCy U hU
  have H := stripEdge_support q a
  change ∀ᵐ y ∂(restrictByMovingSet C (movingFirst ⁻¹' U) (measurable_movingFirst hU)).snd a,
    (a,y) ∈ q.region at H
  rw [Kernel.snd_apply,restrictByMovingSet_apply] at H
  let E := (fun z : X × Y => (a,z)) ⁻¹' (movingFirst ⁻¹' U)
  let F := {y : Y | (a,y) ∉ q.region}
  have hF : MeasurableSet F := (measurable_prodMk_left q.measurable_region).compl
  have h := ae_iff.mp H
  change ((C a).restrict E).snd F = 0 at h
  rw [Measure.snd_apply hF] at h
  have hh : ∀ᵐ z ∂(C a).restrict E, (a,z.2) ∈ q.region := ae_iff.mpr h
  rwa [ae_restrict_iff' (measurable_prodMk_left (measurable_movingFirst hU))] at hh

omit [MeasurableSpace.CountableOrCountablyGenerated A Y] in
private theorem ae_backwardStripStep (π : Kernel A (X × Y)) [IsFiniteKernel π]
    (rx : Kernel A X) [IsFiniteKernel rx] (hπx : ∀ a, (π a).fst ≪ rx a)
    (V : Set (A × Y)) (hV : MeasurableSet V) (a : A) :
    ∀ᵐ z ∂π a, (a,z.2) ∈ V → (a,z.1) ∈ (backwardStripStep π rx hπx V hV).region := by
  let q := backwardStripStep π rx hπx V hV
  have H := stripEdge_support q a
  change ∀ᵐ x ∂(restrictByMovingSet π (movingSecond ⁻¹' V) (measurable_movingSecond hV)).fst a,
    (a,x) ∈ q.region at H
  rw [Kernel.fst_apply,restrictByMovingSet_apply] at H
  let E := (fun z : X × Y => (a,z)) ⁻¹' (movingSecond ⁻¹' V)
  let F := {x : X | (a,x) ∉ q.region}
  have hF : MeasurableSet F := (measurable_prodMk_left q.measurable_region).compl
  have h := ae_iff.mp H
  change ((π a).restrict E).fst F = 0 at h
  rw [Measure.fst_apply hF] at h
  have hh : ∀ᵐ z ∂(π a).restrict E, (a,z.1) ∈ q.region := ae_iff.mpr h
  rwa [ae_restrict_iff' (measurable_prodMk_left (measurable_movingSecond hV))] at hh


noncomputable def stripReachX (C π : Kernel A (X × Y)) [IsFiniteKernel C] [IsFiniteKernel π]
    (rx : Kernel A X) (ry : Kernel A Y) [IsFiniteKernel rx] [IsFiniteKernel ry]
    (hCy : ∀ a, (C a).snd ≪ ry a) (hπx : ∀ a, (π a).fst ≪ rx a)
    (s : StripEdgeRead X rx) : ℕ → StripEdgeRead X rx
  | 0 => s
  | n+1 =>
    let u := stripReachX C π rx ry hCy hπx s n
    let v := forwardStripStep C ry hCy u.region u.measurable_region
    backwardStripStep π rx hπx v.region v.measurable_region

noncomputable def stripReachY (C π : Kernel A (X × Y)) [IsFiniteKernel C] [IsFiniteKernel π]
    (rx : Kernel A X) (ry : Kernel A Y) [IsFiniteKernel rx] [IsFiniteKernel ry]
    (hCy : ∀ a, (C a).snd ≪ ry a) (hπx : ∀ a, (π a).fst ≪ rx a)
    (s : StripEdgeRead X rx) (n : ℕ) : StripEdgeRead Y ry :=
  let u := stripReachX C π rx ry hCy hπx s n
  forwardStripStep C ry hCy u.region u.measurable_region

theorem borel_reachable_cut_of_no_terminal
    (C π : Kernel A (X × Y)) [IsFiniteKernel C] [IsFiniteKernel π]
    (rx : Kernel A X) (ry : Kernel A Y) [IsFiniteKernel rx] [IsFiniteKernel ry]
    (hCy : ∀ a, (C a).snd ≪ ry a) (hπx : ∀ a, (π a).fst ≪ rx a)
    (α : Kernel A X) (β : Kernel A Y)
    (hX : ∀ a, (π a).fst ≤ α a) (hY : ∀ a, (π a).snd ≤ β a)
    (hπC : ∀ a, π a ≪ C a)
    (s : StripEdgeRead X rx) (hs : ∀ a, s.value a = α a-(π a).fst)
    (hNo : ∀ a n, (β a-(π a).snd) ((fun z => (a,z)) ⁻¹'
      (stripReachY C π rx ry hCy hπx s n).region) = 0) :
    ∃ U : Set (A × X), ∃ V : Set (A × Y),
      MeasurableSet U ∧ MeasurableSet V ∧ ∀ a,
      let Uₐ := (fun z => (a,z)) ⁻¹' U
      let Vₐ := (fun z => (a,z)) ⁻¹' V
      (∀ᵐ z ∂C a, z.1 ∈ Uₐ ∨ z.2 ∈ Vₐ) ∧ α a Uₐ + β a Vₐ = π a univ := by
  let Xn := stripReachX C π rx ry hCy hπx s
  let Yn := stripReachY C π rx ry hCy hπx s
  let U := ⋃ n, (Xn n).region
  let V := ⋃ n, (Yn n).region
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun n => (Xn n).measurable_region)
  have hV : MeasurableSet V := MeasurableSet.iUnion (fun n => (Yn n).measurable_region)
  refine ⟨Uᶜ,V,hU.compl,hV,?_⟩
  intro a
  let p := fun z : X => (a,z)
  let q := fun z : Y => (a,z)
  change (∀ᵐ z ∂C a, z.1 ∈ p ⁻¹' Uᶜ ∨ z.2 ∈ q ⁻¹' V) ∧
    α a (p ⁻¹' Uᶜ) + β a (q ⁻¹' V) = π a univ
  rw [Set.preimage_compl]
  apply reachable_strip_exact_cost _ _ _ _ _ _ (measurable_prodMk_left hU)
    (measurable_prodMk_left hV) (hX a) (hY a) (hπC a)
  · have h (n : ℕ) := ae_forwardStripStep C ry hCy (Xn n).region (Xn n).measurable_region a
    filter_upwards [ae_all_iff.2 h] with z hz hXz
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hXz
    exact Set.mem_iUnion.mpr ⟨n,hz n hn⟩
  · have h (n : ℕ) := ae_backwardStripStep π rx hπx (Yn n).region (Yn n).measurable_region a
    filter_upwards [ae_all_iff.2 h] with z hz hYz
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hYz
    exact Set.mem_iUnion.mpr ⟨n+1,hz n hn⟩
  · have h := stripEdge_support s a
    rw [hs a] at h
    have he : ∀ᵐ z ∂α a-(π a).fst, z ∈ p ⁻¹' U :=
      h.mono (fun z hz => Set.mem_iUnion.mpr ⟨0,hz⟩)
    exact ae_iff.mp he
  · rw [Set.preimage_iUnion]
    exact measure_iUnion_null fun n => hNo a n

#print axioms borel_reachable_cut_of_no_terminal

end ParametricStripReach
#print axioms ae_forwardStripStep
#print axioms ae_backwardStripStep

end InvariantsUniversality.Transport.SharpRepair

public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.SharpRepair

variable {P X Y : Type*} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]

theorem finite_ac_inf {ν μ η : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hμ : ν ≪ μ) (hη : ν ≪ η) : ν ≪ μ ⊓ η := by
  let ρ := μ+η
  have hμρ : μ ≪ ρ := Measure.absolutelyContinuous_of_le (by intro s; rw [Measure.add_apply]; exact le_self_add)
  have hηρ : η ≪ ρ := Measure.absolutelyContinuous_of_le (by intro s; rw [Measure.add_apply]; exact le_add_self)
  let f := μ.rnDeriv ρ
  let g := η.rnDeriv ρ
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have hfr : ρ.withDensity f = μ := Measure.withDensity_rnDeriv_eq _ _ hμρ
  have hgr : ρ.withDensity g = η := Measure.withDensity_rnDeriv_eq _ _ hηρ
  have he : ρ.withDensity (fun x => min (f x) (g x)) = μ ⊓ η := by
    rw [physical_density_inf ρ hf hg,hfr,hgr]
  let U := {x | min (f x) (g x) ≠ 0}
  have hU : MeasurableSet U := ((hf.min hg) (measurableSet_singleton _)).compl
  have hUν : ∀ᵐ x ∂ν, x ∈ U := by
    have hνf : ∀ᵐ x ∂ν, f x ≠ 0 := by
      apply hμ.ae_le
      rw [← hfr]
      exact (ae_withDensity_iff_ae_restrict hf).2 (ae_restrict_mem (hf (measurableSet_singleton _)).compl)
    have hνg : ∀ᵐ x ∂ν, g x ≠ 0 := by
      apply hη.ae_le
      rw [← hgr]
      exact (ae_withDensity_iff_ae_restrict hg).2 (ae_restrict_mem (hg (measurableSet_singleton _)).compl)
    filter_upwards [hνf,hνg] with x hx hy
    change min (f x) (g x) ≠ 0
    exact ne_of_gt (lt_min (pos_iff_ne_zero.2 hx) (pos_iff_ne_zero.2 hy))
  have hνρ := (hμ.trans hμρ).restrict U
  rw [Measure.restrict_eq_self_of_ae_mem hUν] at hνρ
  apply hνρ.trans
  refine Measure.AbsolutelyContinuous.mk (fun s _ hs => ?_)
  have hh : ∀ᵐ x ∂μ ⊓ η, x ∉ s := ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hs)
  rw [← he] at hh
  have hh' := (ae_withDensity_iff_ae_restrict (hf.min hg)).1 hh
  simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hh'

theorem overlap_equivalent_on_carrier
    (m r w : Measure X) [IsFiniteMeasure m] [IsFiniteMeasure w]
    (U : Set X) (hU : MeasurableSet U)
    (hm : m ≪ r.restrict U) (hr : r.restrict U ≪ m) (hw : w ≪ r) :
    m ⊓ w ≪ w.restrict U ∧ w.restrict U ≪ m ⊓ w := by
  have hSupport : ∀ᵐ x ∂m, x ∈ U := hm.ae_le (ae_restrict_mem hU)
  have hi : ∀ᵐ x ∂m ⊓ w, x ∈ U :=
    (Measure.absolutelyContinuous_of_le inf_le_left).ae_le hSupport
  constructor
  · have h := (Measure.absolutelyContinuous_of_le (inf_le_right : m ⊓ w ≤ w)).restrict U
    rwa [Measure.restrict_eq_self_of_ae_mem hi] at h
  · exact finite_ac_inf ((hw.restrict U).trans hr)
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

private theorem push_density_along_measurable (p : Measure P) [IsFiniteMeasure p]
    {f : P → X} (hf : Measurable f) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (p.withDensity (g ∘ f)).map f = (p.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs,
    setLIntegral_map hs hg hf]
  rfl

private theorem map_pair_compProd_readout (p : Measure P) [IsFiniteMeasure p]
    {f : P → X} (hf : Measurable f) (L : Kernel X Y) [IsMarkovKernel L] :
    (p ⊗ₘ L.comap f hf).map (fun z => (f z.1,z.2)) = (p.map f) ⊗ₘ L := by
  let _ := p.isFiniteMeasure_map f
  ext s hs
  have hg : Measurable (fun z : P × Y => (f z.1,z.2)) := (hf.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hg hs,Measure.compProd_apply (hg hs),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  simp only [Kernel.comap_apply]
  rfl

theorem exists_transport_glue_step [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace.CountablyGenerated X]
    (p : Measure P) [IsFiniteMeasure p] {f : P → X} (hf : Measurable f)
    (M : Measure (X × Y)) [IsFiniteMeasure M] :
    ∃ Q : Measure (P × Y), ∃ (_ : IsFiniteMeasure Q),
      Q.fst ≤ p ∧ Q.map (fun z => (f z.1,z.2)) = ((p.map f) ⊓ M.fst) ⊗ₘ M.condKernel ∧
      Q.map (fun z => (f z.1,z.2)) ≤ M := by
  let _ := p.isFiniteMeasure_map f
  let m := (p.map f) ⊓ M.fst
  let _ : IsFiniteMeasure m := isFiniteMeasure_of_le (p.map f) inf_le_left
  let g := m.rnDeriv (p.map f)
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have hg₁ : ∀ᵐ x ∂p.map f, g x ≤ 1 := Measure.rnDeriv_le_one_of_le inf_le_left
  let p' := p.withDensity (g ∘ f)
  have hp' : p' ≤ p := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [withDensity_apply _ hs]
    exact (lintegral_mono_ae (ae_restrict_of_ae (ae_of_ae_map hf.aemeasurable hg₁))).trans_eq
      (by simp)
  let _ := isFiniteMeasure_of_le p hp'
  let Q := p' ⊗ₘ M.condKernel.comap f hf
  have hQ : Q.map (fun z => (f z.1,z.2)) = m ⊗ₘ M.condKernel := by
    rw [show Q = _ from rfl,map_pair_compProd_readout p' hf,push_density_along_measurable p hf hg,
      Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le
        (inf_le_left : m ≤ p.map f))]
  refine ⟨Q,inferInstance,by rw [Measure.fst_compProd]; exact hp',hQ,?_⟩
  rw [hQ]
  have hM : M.fst ⊗ₘ M.condKernel = M := M.disintegrate M.condKernel
  calc
    _ ≤ M.fst ⊗ₘ M.condKernel := ?_
    _ = M := hM
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.compProd_apply hs,Measure.compProd_apply hs]
  exact lintegral_mono' inf_le_right le_rfl

#print axioms finite_ac_inf
#print axioms overlap_equivalent_on_carrier
#print axioms exists_transport_glue_step

theorem physical_ac_map {μ ν : Measure P} (h : μ ≪ ν) {f : P → X} (hf : Measurable f) :
     μ.map f ≪ ν.map f := Measure.AbsolutelyContinuous.mk fun s hs h0 => by
  simp only [Measure.map_apply hf hs] at h0 ⊢
  exact h h0

private theorem compProd_left_restrict_read (r : Measure X) [IsFiniteMeasure r]
    (L : Kernel X Y) [IsMarkovKernel L] (U : Set X) (hU : MeasurableSet U) :
    (r.restrict U) ⊗ₘ L = (r ⊗ₘ L).restrict (Prod.fst ⁻¹' U) := by
  ext s hs
  rw [Measure.compProd_apply hs, Measure.restrict_apply hs,
    Measure.compProd_apply (hs.inter (measurable_fst hU)),← lintegral_indicator hU]
  apply lintegral_congr
  intro x
  by_cases hh : x ∈ U
  · have he : Prod.mk x ⁻¹' (s ∩ Prod.fst ⁻¹' U) = Prod.mk x ⁻¹' s := by
      ext y
      simp [hh]
    rw [he]
    exact Set.indicator_of_mem hh _
  · have he : Prod.mk x ⁻¹' (s ∩ Prod.fst ⁻¹' U) = ∅ := by
      ext y
      simp [hh]
    rw [he,measure_empty]
    exact Set.indicator_of_notMem hh _

theorem exists_transport_glue_carrier [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace.CountablyGenerated X]
    (p : Measure P) [IsFiniteMeasure p] {f : P → X} (hf : Measurable f)
    (M : Measure (X × Y)) [IsFiniteMeasure M] (r : Measure X)
    (U : Set X) (hU : MeasurableSet U)
    (hm : p.map f ≪ r.restrict U) (hr : r.restrict U ≪ p.map f) (hM : M.fst ≪ r) :
    ∃ Q : Measure (P × Y), ∃ (_ : IsFiniteMeasure Q),
      Q.fst ≤ p ∧ Q.map (fun z => (f z.1,z.2)) ≤ M ∧
      Q.snd ≪ (M.restrict (Prod.fst ⁻¹' U)).snd ∧
      (M.restrict (Prod.fst ⁻¹' U)).snd ≪ Q.snd := by
  obtain ⟨Q,hQF,hQP,hQ,hQM⟩ := exists_transport_glue_step p hf M
  let _ := hQF
  let _ := p.isFiniteMeasure_map f
  let m := p.map f ⊓ M.fst
  let _ : IsFiniteMeasure m := isFiniteMeasure_of_le (p.map f) inf_le_left
  obtain ⟨hs,ht⟩ := overlap_equivalent_on_carrier (p.map f) r M.fst U hU hm hr hM
  have hD : M.fst.restrict U ⊗ₘ M.condKernel = M.restrict (Prod.fst ⁻¹' U) := by
    rw [compProd_left_restrict_read _ _ _ hU,M.disintegrate M.condKernel]
  have hc := hs.compProd_left M.condKernel
  have hd := ht.compProd_left M.condKernel
  rw [hD,← hQ] at hc hd
  have hmap : (Q.map (fun z => (f z.1,z.2))).map Prod.snd = Q.snd := by
    have he : Measurable (fun z : P × Y => (f z.1,z.2)) := (hf.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map measurable_snd he]
    rfl
  have hc' := physical_ac_map hc measurable_snd
  have hd' := physical_ac_map hd measurable_snd
  rw [hmap] at hc' hd'
  exact ⟨Q,hQF,hQP,hQM,hc',hd'⟩

#print axioms exists_transport_glue_carrier


theorem exists_clipped_endpoint (p : Measure P) [IsFiniteMeasure p]
    {f : P → X} (hf : Measurable f) (r : Measure X) :
    ∃ p' : Measure P, ∃ (_ : IsFiniteMeasure p'), p' ≤ p ∧ p'.map f = p.map f ⊓ r := by
  let _ := p.isFiniteMeasure_map f
  let m := p.map f ⊓ r
  let _ : IsFiniteMeasure m := isFiniteMeasure_of_le (p.map f) inf_le_left
  let g := m.rnDeriv (p.map f)
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have hg₁ : ∀ᵐ x ∂p.map f, g x ≤ 1 := Measure.rnDeriv_le_one_of_le inf_le_left
  let p' := p.withDensity (g ∘ f)
  have hp' : p' ≤ p := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [withDensity_apply _ hs]
    exact (lintegral_mono_ae (ae_restrict_of_ae (ae_of_ae_map hf.aemeasurable hg₁))).trans_eq (by simp)
  let _ := isFiniteMeasure_of_le p hp'
  refine ⟨p',inferInstance,hp',?_⟩
  rw [show p' = _ from rfl,push_density_along_measurable p hf hg]
  exact Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (inf_le_left : m ≤ p.map f))

set_option maxHeartbeats 1000000 in
theorem positive_path_improves_band (n : ℕ) (D π : Measure (X × Y)) [IsFiniteMeasure π]
    (α : Measure X) (β : Measure Y) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : π.fst ≤ α) (hβ : π.snd ≤ β) (hπD : π ≪ D)
    (W : Measure (PairInput n X Y)) [IsFiniteMeasure W]
    (hW : 0 < W univ)
    (hX : W.map (fun w => w.1 0) ≤ α-π.fst)
    (hY : W.map (fun w => w.2 (Fin.last n)) ≤ β-π.snd)
    (hF : ∀ i : Fin (n+1), W.map (fun w => (w.1 i,w.2 i)) ≤ D)
    (hB : ∀ i : Fin n, W.map (fun w => (w.1 i.succ,w.2 i.castSucc)) ≤ π) :
    ∃ ρ : Measure (X × Y), ∃ (_ : IsFiniteMeasure ρ),
      ρ.fst ≤ α ∧ ρ.snd ≤ β ∧ ρ ≪ D ∧ π univ < ρ univ := by
  let e : ℝ≥0∞ := (n+1 : ℕ)
  let t := e⁻¹
  have he : 1 ≤ e := by dsimp only [e]; exact_mod_cast Nat.succ_pos n
  have ht : t ≤ 1 := ENNReal.inv_le_one.2 he
  have ht0 : t ≠ 0 := by simp [t,e]
  let B : PhysicalPathBank X Y := fun k =>
    if h : k = n then h.symm ▸ (t • W) else 0
  have hBk : B n = t • W := by simp [B]
  have hn0 (k : ℕ) (h : k ≠ n) : B k = 0 := by simp [B,h]
  have hsf : pathForwardLaw B = ∑ i : Fin (n+1), (t • W).map (pathFwd n i) := by
    ext s hs
    rw [pathForwardLaw,Measure.sum_apply _ hs,tsum_eq_single n]
    · rw [hBk]
    · intro k hk
      simp [hn0 k hk]
  have hsb : pathBackwardLaw B = ∑ i : Fin n, (t • W).map (pathBwd n i) := by
    ext s hs
    rw [pathBackwardLaw,Measure.sum_apply _ hs,tsum_eq_single n]
    · rw [hBk]
    · intro k hk
      simp [hn0 k hk]
  have hsx : pathStartLaw B = (t • W).map (fun w => w.1 0) := by
    ext s hs
    rw [pathStartLaw,Measure.sum_apply _ hs,tsum_eq_single n]
    · rw [hBk]
    · intro k hk
      simp [hn0 k hk]
  have hsy : pathEndLaw B = (t • W).map (fun w => w.2 (Fin.last n)) := by
    ext s hs
    rw [pathEndLaw,Measure.sum_apply _ hs,tsum_eq_single n]
    · rw [hBk]
    · intro k hk
      simp [hn0 k hk]
  have hScale : t • W ≤ W := by
    intro s
    rw [Measure.smul_apply,smul_eq_mul]
    exact (mul_le_mul_left ht _).trans_eq (one_mul _)
  have hfA : pathForwardLaw B ≪ D := by
    refine Measure.AbsolutelyContinuous.mk (fun s hs hn => ?_)
    rw [hsf,Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i _
    exact (Measure.absolutelyContinuous_of_le ((Measure.map_mono hScale (measurable_pathFwd n i)).trans (hF i))) hn
  have hbA : pathBackwardLaw B ≤ π := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [hsb,Measure.finsetSum_apply]
    calc
      _ ≤ ∑ _i : Fin n, t * π s := by
        apply Finset.sum_le_sum
        intro i _
        rw [Measure.map_apply (measurable_pathBwd n i) hs,Measure.smul_apply,smul_eq_mul,
          ← Measure.map_apply (measurable_pathBwd n i) hs]
        exact mul_le_mul_right (hB i s) _
      _ = t * ((n : ℝ≥0∞) * π s) := by
        simp [nsmul_eq_mul,mul_left_comm]
      _ ≤ π s := by
        rw [← mul_assoc]
        have hb : t * (n : ℝ≥0∞) ≤ 1 := by
          have hne : e ≠ 0 := by simp [e]
          have hnt : e ≠ ⊤ := by simp [e]
          exact (mul_le_mul_right (show (n : ℝ≥0∞) ≤ e by dsimp only [e]; exact_mod_cast Nat.le_succ n) _).trans_eq
            (ENNReal.inv_mul_cancel hne hnt)
        exact (mul_le_mul_left hb _).trans_eq (one_mul _)
  have hxA : pathStartLaw B ≤ α-π.fst := by
    rw [hsx]
    have hm : Measurable (fun w : PairInput n X Y => w.1 0) := (measurable_pi_apply _).comp measurable_fst
    exact (Measure.map_mono hScale hm).trans hX
  have hyA : pathEndLaw B ≤ β-π.snd := by
    rw [hsy]
    have hm : Measurable (fun w : PairInput n X Y => w.2 (Fin.last n)) := (measurable_pi_apply _).comp measurable_snd
    exact (Measure.map_mono hScale hm).trans hY
  have hδ : 0 < pathStartLaw B univ := by
    have hm : Measurable (fun w : PairInput n X Y => w.1 0) := (measurable_pi_apply _).comp measurable_fst
    rw [hsx,Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,Measure.smul_apply,smul_eq_mul]
    exact pos_iff_ne_zero.2 (mul_ne_zero ht0 hW.ne')
  obtain ⟨hh,hA,hD,_,hMass,_⟩ := flipPhysicalPaths_certificate π B α β hbA hxA hyA hα hβ
    (fun _ _ => True) (by simp) (by simp) ⊤ (by simp)
  refine ⟨flipPhysicalPaths π B,hh,hA,hD,?_,?_⟩
  · exact Measure.AbsolutelyContinuous.add_left_iff.2
      ⟨(Measure.absolutelyContinuous_of_le Measure.sub_le).trans hπD,hfA⟩
  · rw [hMass]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hδ.ne'

#print axioms positive_path_improves_band


section ActualAlternatingReach

private theorem map_swap_fst (M : Measure (X × Y)) : (M.map Prod.swap).fst = M.snd := by
  change (M.map Prod.swap).map Prod.fst = M.map Prod.snd
  rw [Measure.map_map measurable_fst measurable_swap]
  rfl

private theorem map_swap_restricted_snd (M : Measure (X × Y))
    (V : Set Y) (hV : MeasurableSet V) :
    ((M.map Prod.swap).restrict (Prod.fst ⁻¹' V)).snd = (M.restrict (Prod.snd ⁻¹' V)).fst := by
  have H : (Prod.swap : X × Y → Y × X) ⁻¹' (Prod.fst ⁻¹' V) = Prod.snd ⁻¹' V := rfl
  rw [Measure.restrict_map measurable_swap (measurable_fst hV),H]
  change ((M.restrict (Prod.snd ⁻¹' V)).map Prod.swap).map Prod.snd =
    (M.restrict (Prod.snd ⁻¹' V)).map Prod.fst
  rw [Measure.map_map measurable_snd measurable_swap]
  rfl

private def startPair (z : X × Y) : PairInput 0 X Y := (fun _ => z.1,fun _ => z.2)

private theorem measurable_startPair : Measurable (startPair (X:=X) (Y:=Y)) :=
  by
    have hx : Measurable (fun z : X × Y => fun _ : Fin 1 => z.1) := Measurable.of_eval (fun _ => measurable_fst)
    have hy : Measurable (fun z : X × Y => fun _ : Fin 1 => z.2) := Measurable.of_eval (fun _ => measurable_snd)
    exact hx.prodMk hy

private def extendPair (n : ℕ) (z : (PairInput n X Y × X) × Y) : PairInput (n+1) X Y :=
  (Fin.snoc z.1.1.1 z.1.2, Fin.snoc z.1.1.2 z.2)

private theorem measurable_extendPair (n : ℕ) : Measurable (extendPair (X:=X) (Y:=Y) n) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact measurable_snd.comp measurable_fst
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  · apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact measurable_snd
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))

private theorem read_old_map_le (Q : Measure ((P × X) × Y)) (M : Measure (P × X)) (p : Measure P)
    (hQ : Q.fst ≤ M) (hM : M.fst ≤ p) {B : Type*} [MeasurableSpace B]
    {f : P → B} (hf : Measurable f) :
    Q.map (fun z => f z.1.1) ≤ p.map f := by
  have h1 : Q.map (fun z => f z.1.1) = (Q.fst.fst).map f := by
    change Q.map (fun z => f z.1.1) = ((Q.map Prod.fst).map Prod.fst).map f
    rw [Measure.map_map measurable_fst measurable_fst,
      Measure.map_map hf (measurable_fst.comp measurable_fst)]
    rfl
  rw [h1]
  exact Measure.map_mono ((Measure.fst_mono hQ).trans hM) hf

variable [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]

set_option maxHeartbeats 2000000 in
theorem exists_reach_actual_paths (C π : Measure (X × Y)) [IsFiniteMeasure C] [IsFiniteMeasure π]
    (a : Measure X) [IsFiniteMeasure a] (rx : Measure X) (ry : Measure Y)
    (hCX : C.fst ≪ rx) (hπY : π.snd ≪ ry)
    (U : ℕ → Set X) (V : ℕ → Set Y)
    (hU : ∀ n, MeasurableSet (U n)) (hV : ∀ n, MeasurableSet (V n))
    (ha : a ≪ rx.restrict (U 0)) (ha' : rx.restrict (U 0) ≪ a)
    (hF : ∀ n, (C.restrict (Prod.fst ⁻¹' U n)).snd ≪ ry.restrict (V n) ∧
      ry.restrict (V n) ≪ (C.restrict (Prod.fst ⁻¹' U n)).snd)
    (hB : ∀ n, (π.restrict (Prod.snd ⁻¹' V n)).fst ≪ rx.restrict (U (n+1)) ∧
      rx.restrict (U (n+1)) ≪ (π.restrict (Prod.snd ⁻¹' V n)).fst) :
    ∀ n, ∃ Q : Measure (PairInput n X Y), ∃ (_ : IsFiniteMeasure Q),
      Q.map (fun w => w.1 0) ≤ a ∧
      (∀ i : Fin (n+1), Q.map (fun w => (w.1 i,w.2 i)) ≤ C) ∧
      (∀ i : Fin n, Q.map (fun w => (w.1 i.succ,w.2 i.castSucc)) ≤ π) ∧
      Q.map (fun w => w.2 (Fin.last n)) ≪ ry.restrict (V n) ∧
      ry.restrict (V n) ≪ Q.map (fun w => w.2 (Fin.last n)) := by
  intro n
  induction n with
  | zero =>
    have hm : a.map id ≪ rx.restrict (U 0) := by rw [Measure.map_id]; exact ha
    have hn : rx.restrict (U 0) ≪ a.map id := by rw [Measure.map_id]; exact ha'
    obtain ⟨Q,hQF,hQX,hQY,hqy,hyq⟩ := exists_transport_glue_carrier a measurable_id C rx (U 0)
      (hU 0) hm hn hCX
    let _ := hQF
    have h₁ : (Q.map startPair).map (fun w : PairInput 0 X Y => w.1 0) = Q.fst := by
      have hh : Measurable (fun w : PairInput 0 X Y => w.1 0) := (measurable_pi_apply _).comp measurable_fst
      rw [Measure.map_map hh measurable_startPair]
      rfl
    have h₂ : (Q.map startPair).map (fun w : PairInput 0 X Y => w.2 (Fin.last 0)) = Q.snd := by
      have hh : Measurable (fun w : PairInput 0 X Y => w.2 (Fin.last 0)) := (measurable_pi_apply _).comp measurable_snd
      rw [Measure.map_map hh measurable_startPair]
      rfl
    refine ⟨Q.map startPair,Q.isFiniteMeasure_map _,h₁.symm ▸ hQX,fun i => ?_,fun i => i.elim0,
      h₂.symm ▸ hqy.trans (hF 0).1,h₂.symm ▸ (hF 0).2.trans hyq⟩
    change (Q.map startPair).map (pathFwd 0 i) ≤ C
    rw [Measure.map_map (measurable_pathFwd 0 i) measurable_startPair]
    exact hQY
  | succ n ih =>
    obtain ⟨P0,hP0F,hP0X,hP0Fwd,hP0Bwd,hP0Y,hP0Y'⟩ := ih
    let _ := hP0F
    let ψ : PairInput n X Y → Y := fun w => w.2 (Fin.last n)
    have hψ : Measurable ψ := (measurable_pi_apply _).comp measurable_snd
    let π' := π.map Prod.swap
    let _ := π.isFiniteMeasure_map (Prod.swap : X × Y → Y × X)
    have hπ' : π'.fst ≪ ry := by
      rw [map_swap_fst]; exact hπY
    obtain ⟨P1,hP1F,hP10,hP1back,hP1X,hP1X'⟩ :=
      exists_transport_glue_carrier P0 hψ π' ry (V n) (hV n) hP0Y hP0Y' hπ'
    let _ := hP1F
    rw [map_swap_restricted_snd π (V n) (hV n)] at hP1X hP1X'
    obtain ⟨P2,hP2F,hP21,hP2fwd,hP2Y,hP2Y'⟩ :=
      exists_transport_glue_carrier P1 measurable_snd C rx (U (n+1)) (hU (n+1))
        (hP1X.trans (hB n).1) ((hB n).2.trans hP1X') hCX
    let _ := hP2F
    let Q := P2.map (extendPair n)
    have h₁ : Q.map (fun w => w.1 0) ≤ a := by
      have h0 : (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc := rfl
      have h0me : Measurable (fun w : PairInput (n+1) X Y => w.1 0) :=
        (measurable_pi_apply _).comp measurable_fst
      rw [show Q = _ from rfl,Measure.map_map h0me (measurable_extendPair n)]
      simp only [Function.comp_def,h0,extendPair,Fin.snoc_castSucc]
      exact (read_old_map_le P2 P1 P0 hP21 hP10 ((measurable_pi_apply _).comp measurable_fst)).trans hP0X
    have h₂ : Q.map (fun w => w.2 (Fin.last (n+1))) = P2.snd := by
      have hme : Measurable (fun w : PairInput (n+1) X Y => w.2 (Fin.last (n+1))) :=
        (measurable_pi_apply _).comp measurable_snd
      rw [show Q = _ from rfl,Measure.map_map hme (measurable_extendPair n)]
      simp only [Function.comp_def,extendPair,Fin.snoc_last]
      rfl
    refine ⟨Q,P2.isFiniteMeasure_map _,h₁,?_,?_,h₂.symm ▸ hP2Y.trans (hF (n+1)).1,
      h₂.symm ▸ (hF (n+1)).2.trans hP2Y'⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change (P2.map (extendPair n)).map (pathFwd (n+1) (Fin.last (n+1))) ≤ C
        rw [Measure.map_map (measurable_pathFwd _ _) (measurable_extendPair n)]
        simpa only [Function.comp_def,pathFwd,extendPair,Fin.snoc_last] using hP2fwd
      · change (P2.map (extendPair n)).map (pathFwd (n+1) j.castSucc) ≤ C
        rw [Measure.map_map (measurable_pathFwd _ _) (measurable_extendPair n)]
        simp only [Function.comp_def,pathFwd,extendPair,Fin.snoc_castSucc]
        exact (read_old_map_le P2 P1 P0 hP21 hP10 (measurable_pathFwd n j)).trans (hP0Fwd j)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change (P2.map (extendPair n)).map (pathBwd (n+1) (Fin.last n)) ≤ π
        rw [Measure.map_map (measurable_pathBwd _ _) (measurable_extendPair n)]
        simp only [Function.comp_def,pathBwd,extendPair,Fin.succ_last,Fin.snoc_last,Fin.snoc_castSucc]
        have hme : Measurable (fun z : PairInput n X Y × X => (ψ z.1,z.2)) :=
          (hψ.comp measurable_fst).prodMk measurable_snd
        have hh := Measure.map_mono (Measure.map_mono hP21 hme |>.trans hP1back) measurable_swap
        change ((P2.map Prod.fst).map (fun z => (ψ z.1,z.2))).map Prod.swap ≤
          (π.map Prod.swap).map Prod.swap at hh
        rw [Measure.map_map measurable_swap hme,Measure.map_map (measurable_swap.comp hme) measurable_fst,
          Measure.map_map measurable_swap measurable_swap] at hh
        simp only [Function.comp_def,Prod.swap_prod_mk,Prod.swap_swap] at hh
        change P2.map (fun z => (z.1.2,ψ z.1.1)) ≤ π.map id at hh
        rw [Measure.map_id] at hh
        exact hh
      · change (P2.map (extendPair n)).map (pathBwd (n+1) j.castSucc) ≤ π
        rw [Measure.map_map (measurable_pathBwd _ _) (measurable_extendPair n)]
        simp only [Function.comp_def,pathBwd,extendPair,← Fin.castSucc_succ,Fin.snoc_castSucc]
        exact (read_old_map_le P2 P1 P0 hP21 hP10 (measurable_pathBwd n j)).trans (hP0Bwd j)

end ActualAlternatingReach
#print axioms exists_reach_actual_paths


section PhysicalBandBorelCover
variable {A : Type*} [MeasurableSpace A]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace.CountableOrCountablyGenerated A X]
    [MeasurableSpace.CountableOrCountablyGenerated A Y]

set_option maxHeartbeats 2000000 in
theorem borel_exact_band_strip_cover
    (C π : Kernel A (X × Y)) [IsFiniteKernel C] [IsFiniteKernel π]
    (α : Kernel A X) (β : Kernel A Y) [IsFiniteKernel α] [IsFiniteKernel β]
    (hX : ∀ a, (π a).fst ≤ α a) (hY : ∀ a, (π a).snd ≤ β a)
    (hπC : ∀ a, π a ≪ C a)
    (hMax : ∀ a (ρ : Measure (X × Y)) [IsFiniteMeasure ρ],
      ρ.fst ≤ α a → ρ.snd ≤ β a → ρ ≪ C a → ρ univ ≤ π a univ) :
    ∃ U : Set (A × X), ∃ V : Set (A × Y),
      MeasurableSet U ∧ MeasurableSet V ∧ ∀ a,
      let Uₐ := (fun z => (a,z)) ⁻¹' U
      let Vₐ := (fun z => (a,z)) ⁻¹' V
      (∀ᵐ z ∂C a, z.1 ∈ Uₐ ∨ z.2 ∈ Vₐ) ∧ α a Uₐ + β a Vₐ = π a univ := by
  let rx := C.fst + α
  let ry := C.snd + β
  have hcX (a : A) : (C a).fst ≪ rx a := by
    apply Measure.absolutelyContinuous_of_le
    intro t
    rw [show rx = _ from rfl,add_apply,Kernel.fst_apply,Measure.add_apply]
    exact le_self_add
  have hcY (a : A) : (C a).snd ≪ ry a := by
    apply Measure.absolutelyContinuous_of_le
    intro t
    rw [show ry = _ from rfl,add_apply,Kernel.snd_apply,Measure.add_apply]
    exact le_self_add
  have haX (a : A) : α a ≪ rx a := by
    apply Measure.absolutelyContinuous_of_le
    intro t
    rw [show rx = _ from rfl,add_apply,Measure.add_apply]
    exact le_add_self
  have hbY (a : A) : β a ≪ ry a := by
    apply Measure.absolutelyContinuous_of_le
    intro t
    rw [show ry = _ from rfl,add_apply,Measure.add_apply]
    exact le_add_self
  have hπX (a : A) : (π a).fst ≪ rx a :=
    (Measure.absolutelyContinuous_of_le (hX a)).trans (haX a)
  have hπY (a : A) : (π a).snd ≪ ry a :=
    (Measure.absolutelyContinuous_of_le (hY a)).trans (hbY a)
  have hhX : π.fst ≤ α := by
    intro a
    rw [Kernel.fst_apply]
    exact hX a
  let A₀ := physicalKernelSub α π.fst hhX
  let _ : IsFiniteKernel A₀ := isFiniteKernel_of_le (ν:=α) (fun a => by
    rw [show A₀ = _ from rfl,physicalKernelSub_apply]
    exact Measure.sub_le)
  have hA₀AC (a : A) : A₀ a ≪ rx a := by
    apply (Measure.absolutelyContinuous_of_le ?_).trans (haX a)
    rw [show A₀ = _ from rfl,physicalKernelSub_apply]
    exact Measure.sub_le
  let s := stripEdgeRead A₀ rx hA₀AC
  have hs (a : A) : s.value a = α a-(π a).fst := by
    change A₀ a = _
    rw [show A₀ = _ from rfl,physicalKernelSub_apply,Kernel.fst_apply]
    rfl
  apply borel_reachable_cut_of_no_terminal C π rx ry hcY hπX α β hX hY hπC s hs
  intro a n
  let Xn := stripReachX C π rx ry hcY hπX s
  let Yn := stripReachY C π rx ry hcY hπX s
  let U (k : ℕ) := (fun z : X => (a,z)) ⁻¹' (Xn k).region
  let V (k : ℕ) := (fun z : Y => (a,z)) ⁻¹' (Yn k).region
  have hU (k : ℕ) : MeasurableSet (U k) := measurable_prodMk_left (Xn k).measurable_region
  have hV (k : ℕ) : MeasurableSet (V k) := measurable_prodMk_left (Yn k).measurable_region
  have ho := s.exact_ac a
  rw [hs a] at ho
  have hF (k : ℕ) : ((C a).restrict (Prod.fst ⁻¹' U k)).snd ≪ (ry a).restrict (V k) ∧
      (ry a).restrict (V k) ≪ ((C a).restrict (Prod.fst ⁻¹' U k)).snd := by
    have h :=
      (Yn k).exact_ac a
    change (restrictByMovingSet C (movingFirst ⁻¹' (Xn k).region)
          (measurable_movingFirst (Xn k).measurable_region)).snd a ≪ _ ∧ _ ≪
      (restrictByMovingSet C (movingFirst ⁻¹' (Xn k).region)
          (measurable_movingFirst (Xn k).measurable_region)).snd a at h
    rw [Kernel.snd_apply,restrictByMovingSet_apply] at h
    exact h
  have hB (k : ℕ) : ((π a).restrict (Prod.snd ⁻¹' V k)).fst ≪ (rx a).restrict (U (k+1)) ∧
      (rx a).restrict (U (k+1)) ≪ ((π a).restrict (Prod.snd ⁻¹' V k)).fst := by
    have h := (Xn (k+1)).exact_ac a
    change (restrictByMovingSet π (movingSecond ⁻¹' (Yn k).region)
          (measurable_movingSecond (Yn k).measurable_region)).fst a ≪ _ ∧ _ ≪
      (restrictByMovingSet π (movingSecond ⁻¹' (Yn k).region)
          (measurable_movingSecond (Yn k).measurable_region)).fst a at h
    rw [Kernel.fst_apply,restrictByMovingSet_apply] at h
    exact h
  obtain ⟨Q,hQF,hQX,hQFwd,hQBwd,_,hQEnd⟩ :=
    exists_reach_actual_paths (C a) (π a) (α a-(π a).fst) (rx a) (ry a)
      (hcX a) (hπY a) U V hU hV ho.1 ho.2 hF hB n
  let _ := hQF
  let f : PairInput n X Y → Y := fun w => w.2 (Fin.last n)
  have hf : Measurable f := (measurable_pi_apply _).comp measurable_snd
  let B := β a-(π a).snd
  have hBr : B ≪ ry a :=
    (Measure.absolutelyContinuous_of_le Measure.sub_le).trans (hbY a)
  let _ := Q.isFiniteMeasure_map f
  have hBq : B.restrict (V n) ≪ Q.map f := (hBr.restrict _).trans hQEnd
  have hBmin : B.restrict (V n) ≪ Q.map f ⊓ B :=
    finite_ac_inf hBq (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  obtain ⟨W,hWF,hWQ,hWRead⟩ := exists_clipped_endpoint Q hf B
  let _ := hWF
  change B (V n) = 0
  by_contra hz
  have hW : 0 < W univ := by
    apply pos_iff_ne_zero.2
    intro hh
    have he : (Q.map f ⊓ B) univ = 0 := by
      rw [← hWRead,Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,hh]
    have he' := hBmin he
    exact hz (by simpa only [Measure.restrict_apply_univ] using he')
  obtain ⟨p,hpF,hpx,hpy,hpc,hGain⟩ := positive_path_improves_band n (C a) (π a) (α a) (β a)
    (hX a) (hY a) (hπC a) W hW
    ((Measure.map_mono hWQ ((measurable_pi_apply (0 : Fin (n+1))).comp measurable_fst)).trans hQX)
    (hWRead ▸ inf_le_right)
    (fun i => (Measure.map_mono hWQ (measurable_pathFwd n i)).trans (hQFwd i))
    (fun i => (Measure.map_mono hWQ (measurable_pathBwd n i)).trans (hQBwd i))
  let _ := hpF
  exact (not_lt_of_ge (hMax a p hpx hpy hpc)) hGain

end PhysicalBandBorelCover
#print axioms borel_exact_band_strip_cover

end InvariantsUniversality.Transport.SharpRepair
