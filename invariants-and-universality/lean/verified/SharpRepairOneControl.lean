module
public import SharpRepairBorelBandMaximizer
public import SharpRepairBorelExactBandCover
public import SharpRepairAnalyticControlSeed
import all SharpRepairBandPreservingStep
import all SharpRepairPhysicalAccount
import all SharpRepairParametricBorelAccount

public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators
namespace InvariantsUniversality.Transport.SharpRepair
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

section ExactFixedControlRepair
private theorem absCont_carried_core (C T : Measure (X × Y))
    (S D : Set (X × Y)) (hFull : C (S \ D) = 0)
    (hAC : T ≪ C) (hS : ∀ᵐ z ∂T, z ∈ S) : T ≪ C.restrict D := by
  have hn : ∀ᵐ z ∂T, z ∉ S \ D := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hAC hFull
  have hD : ∀ᵐ z ∂T, z ∈ D := by
    filter_upwards [hS,hn] with z hz hno
    exact Classical.byContradiction (fun h => hno ⟨hz,h⟩)
  have h := hAC.restrict D
  rwa [Measure.restrict_eq_self_of_ae_mem hD] at h

variable {A : Type*} [MeasurableSpace A]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated A X]
    [MeasurableSpace.CountableOrCountablyGenerated A Y]
    [MeasurableSpace.CountableOrCountablyGenerated A (X × Y)]

set_option maxHeartbeats 2000000 in
theorem borel_repair_from_fixed_control
    (S D : Set (X × Y)) (hD : MeasurableSet D) (hSub : D ⊆ S)
    (x₀ : X) (y₀ : Y)
    (r : Measure (TaggedNode X Y)) [IsFiniteMeasure r]
    (L : Kernel (TaggedNode X Y) (TaggedNode X Y)) [IsMarkovKernel L]
    (hLag : ∀ z, (L ∘ₖ L) z ≪ L z) (hDiag : ∀ z, Kernel.id z ≪ L z)
    (hSym : (r ⊗ₘ L).map Prod.swap = r ⊗ₘ L) (hStat : L ∘ₘ r = r)
    (hFull : physicalForwardControl x₀ y₀ (r ⊗ₘ L) (S \ D) = 0)
    (α : Kernel A X) (β : Kernel A Y) [IsFiniteKernel α] [IsFiniteKernel β]
    (hd : physicalRepairDepth S ≠ ⊤) :
    let C := (physicalForwardControl x₀ y₀ (r ⊗ₘ L)).restrict D
    ∀ (p₀ : BorelBandPlan S (physicalForwardControl x₀ y₀ (r ⊗ₘ L)) α β),
      ∃ ρ : BorelBandPlan S C α β, ∃ U : Set (A × X), ∃ V : Set (A × Y),
        MeasurableSet U ∧ MeasurableSet V ∧
        (letI := ρ.finite; letI := p₀.finite
        ∀ a, let Uₐ := (fun z => (a,z)) ⁻¹' U
             let Vₐ := (fun z => (a,z)) ⁻¹' V
          (∀ᵐ z ∂C, z.1 ∈ Uₐ ∨ z.2 ∈ Vₐ) ∧ α a Uₐ + β a Vₐ = ρ.law a univ ∧
          ((ρ.law a).toSignedMeasure - (p₀.law a).toSignedMeasure).totalVariation univ ≤
             (2*physicalRepairDepth S+1)*(ρ.law a univ-p₀.law a univ)) := by
  classical
  intro C p₀
  let _ : Nonempty X := ⟨x₀⟩
  let _ : Nonempty Y := ⟨y₀⟩
  let F := physicalForwardControl x₀ y₀ (r ⊗ₘ L)
  let _ := p₀.finite
  obtain ⟨ρ,hρ⟩ := borel_band_maximizer S D hD hSub x₀ y₀ r L hLag hDiag hSym hStat hFull α β hd p₀
  let _ := ρ.finite
  have hFF : IsFiniteMeasure F := by
    change IsFiniteMeasure ((r ⊗ₘ L).restrict (range (forwardTag x₀ y₀)) |>.map controlledForwardRead)
    infer_instance
  let _ := hFF
  have hCFin : IsFiniteMeasure C := by change IsFiniteMeasure (F.restrict D); infer_instance
  let _ := hCFin
  let H := Kernel.const A C
  have hρC (a : A) : ρ.law a ≪ C :=
    absCont_carried_core F (ρ.law a) S D hFull (ρ.band a) (ρ.legal a)
  have hρH (a : A) : ρ.law a ≪ H a := by simpa only [H,Kernel.const_apply] using hρC a
  have hMax (a : A) (q : Measure (X × Y)) [IsFiniteMeasure q]
      (hx : q.fst ≤ α a) (hy : q.snd ≤ β a) (hq : q ≪ H a) : q univ ≤ ρ.law a univ := by
    have hqC : q ≪ C := by simpa only [H,Kernel.const_apply] using hq
    have hqF : q ≪ F := hqC.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    have hqD : ∀ᵐ z ∂q, z ∈ D := hqC.ae_le (ae_restrict_mem hD)
    have hqS : ∀ᵐ z ∂q, z ∈ S := hqD.mono hSub
    exact (hρ a).1 q hx hy hqF hqS
  obtain ⟨U,V,hU,hV,hCert⟩ := borel_exact_band_strip_cover H ρ.law α β ρ.first_le ρ.second_le hρH hMax
  refine ⟨⟨ρ.law,ρ.finite,ρ.first_le,ρ.second_le,ρ.legal,hρC⟩,U,V,hU,hV,?_⟩
  intro a
  simpa only [H,Kernel.const_apply] using ⟨(hCert a).1,(hCert a).2,(hρ a).2⟩

end ExactFixedControlRepair
#print axioms borel_repair_from_fixed_control

section OneAnalyticControlAllBudgets
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y]
    [BorelSpace X] [BorelSpace Y] [PolishSpace X] [PolishSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated A X]
    [MeasurableSpace.CountableOrCountablyGenerated A Y]
    [MeasurableSpace.CountableOrCountablyGenerated A (X × Y)]

set_option maxHeartbeats 2500000 in
theorem single_analytic_control_all_borel_budgets
    (S : Set (X × Y)) (hS : AnalyticSet S) (hd : physicalRepairDepth S ≠ ⊤)
    (x₀ : X) (y₀ : Y) (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π₀ : Measure (X × Y)) [IsFiniteMeasure π₀] (hπ₀ : ∀ᵐ z ∂π₀, z ∈ S) :
    ∃ C : Measure (X × Y), IsFiniteMeasure C ∧ π₀ ≪ C ∧ (∀ᵐ z ∂C, z ∈ S) ∧
      (∃ K : ℕ → Set (X × Y), (∀ n, IsCompact (K n) ∧ K n ⊆ S) ∧ C (⋃ n, K n)ᶜ = 0) ∧
      ∀ (α : Kernel A X) (β : Kernel A Y) [IsFiniteKernel α] [IsFiniteKernel β],
        (∀ a, α a ≪ μ) → (∀ a, β a ≪ ν) →
        ∀ p : BorelBandPlan S C α β, ∃ ρ : BorelBandPlan S C α β,
        ∃ U : Set (A × X), ∃ V : Set (A × Y),
        MeasurableSet U ∧ MeasurableSet V ∧
        (letI := p.finite; letI := ρ.finite; ∀ a,
          (∀ (q : Measure (X × Y)) [IsFiniteMeasure q], q.fst ≤ α a → q.snd ≤ β a →
              (∀ᵐ z ∂q, z ∈ S) → q univ ≤ ρ.law a univ) ∧
          α a ((fun z => (a,z)) ⁻¹' U) + β a ((fun z => (a,z)) ⁻¹' V) = ρ.law a univ ∧
          ((ρ.law a).toSignedMeasure - (p.law a).toSignedMeasure).totalVariation univ ≤
            (2*physicalRepairDepth S+1)*(ρ.law a univ-p.law a univ)) := by
  obtain ⟨r,hr,L,hL,D,hLag,hDiag,hSym,hStat,hD,hDS,hFull,hCF,hπC,hK,hRect⟩ :=
    exists_single_analytic_control_seed S hS x₀ y₀ μ ν π₀ hπ₀
  let _ := hr
  let _ := hL
  let F := physicalForwardControl x₀ y₀ (r ⊗ₘ L)
  let C := F.restrict D
  have hCS : ∀ᵐ z ∂C, z ∈ S := (ae_restrict_mem hD).mono hDS
  refine ⟨C,hCF,hπC,hCS,hK,?_⟩
  intro α β ha hb hα hβ p
  let P : BorelBandPlan S F α β := ⟨p.law,p.finite,p.first_le,p.second_le,p.legal,
    fun a => (p.band a).trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)⟩
  obtain ⟨ρ,U,V,hU,hV,hρ⟩ :=
    borel_repair_from_fixed_control S D hD hDS x₀ y₀ r L hLag hDiag hSym hStat hFull α β hd P
  let _ := ρ.finite
  let _ := p.finite
  refine ⟨ρ,U,V,hU,hV,fun a => ⟨?_,(hρ a).2.1,(hρ a).2.2⟩⟩
  intro q hq hqx hqy hqS
  let Uₐ := (fun z : X => (a,z)) ⁻¹' U
  let Vₐ := (fun z : Y => (a,z)) ⁻¹' V
  have hUa : MeasurableSet Uₐ := measurable_prodMk_left hU
  have hVa : MeasurableSet Vₐ := measurable_prodMk_left hV
  have hSet : {z : X × Y | ¬ (z.1 ∈ Uₐ ∨ z.2 ∈ Vₐ)} = Uₐᶜ ×ˢ Vₐᶜ := by
    ext z
    exact not_or
  have hN : C (Uₐᶜ ×ˢ Vₐᶜ) = 0 := by
    have h := ae_iff.mp (hρ a).1
    change C {z : X × Y | ¬ (z.1 ∈ Uₐ ∨ z.2 ∈ Vₐ)} = 0 at h
    rwa [hSet] at h
  have hqN := hRect q ((Measure.absolutelyContinuous_of_le hqx).trans (hα a))
    ((Measure.absolutelyContinuous_of_le hqy).trans (hβ a)) hqS Uₐᶜ Vₐᶜ hUa.compl hVa.compl hN
  have hqCov : ∀ᵐ z ∂q, z.1 ∈ Uₐ ∨ z.2 ∈ Vₐ := ae_iff.mpr
    (by rw [hSet]; exact hqN)
  exact (strip_cover_bounds_plan q (α a) (β a) Uₐ Vₐ hUa hVa hqx hqy hqCov).trans_eq (hρ a).2.1

end OneAnalyticControlAllBudgets
#print axioms single_analytic_control_all_borel_budgets

section ArbitraryFiniteBudgetParameters
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]
    [PolishSpace X] [PolishSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated A X]
    [MeasurableSpace.CountableOrCountablyGenerated A Y]
    [MeasurableSpace.CountableOrCountablyGenerated A (X × Y)]

structure PointwiseFiniteBandPlan (S : Set (X × Y)) (C : Measure (X × Y))
    (α : Kernel A X) (β : Kernel A Y) where
  law : Kernel A (X × Y)
  finite : ∀ a, IsFiniteMeasure (law a)
  first_le : ∀ a, (law a).fst ≤ α a
  second_le : ∀ a, (law a).snd ≤ β a
  legal : ∀ a, ∀ᵐ z ∂law a, z ∈ S
  band : ∀ a, law a ≪ C

private noncomputable def maskEntireKernel {Z : Type*} [MeasurableSpace Z]
    (D : Set A) (hD : MeasurableSet D) (P : Kernel A Z) : Kernel A Z := by
  classical
  refine ⟨fun a => if a ∈ D then P a else 0,?_⟩
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he : (fun a => (if a ∈ D then P a else 0) s) =
      fun a => if a ∈ D then P a s else 0 := by
    funext a
    by_cases ha : a ∈ D <;> simp [ha]
  rw [he]
  exact (P.measurable_coe hs).ite hD measurable_const

private theorem maskEntireKernel_apply {Z : Type*} [MeasurableSpace Z]
    (D : Set A) (hD : MeasurableSet D) (P : Kernel A Z) (a : A) (h : a ∈ D) :
    maskEntireKernel D hD P a = P a := by
  classical
  exact ite_eq_left h

private theorem maskEntireKernel_off {Z : Type*} [MeasurableSpace Z]
    (D : Set A) (hD : MeasurableSet D) (P : Kernel A Z) (a : A) (h : a ∉ D) :
    maskEntireKernel D hD P a = 0 := by
  classical
  exact ite_eq_right h

private theorem maskEntireKernel_finite {Z : Type*} [MeasurableSpace Z]
    (D : Set A) (hD : MeasurableSet D) (P : Kernel A Z) (b : ℝ≥0∞) (hb : b ≠ ⊤)
    (h : ∀ a ∈ D, P a univ ≤ b) : IsFiniteKernel (maskEntireKernel D hD P) := by
  refine ⟨b,hb.lt_top,fun a => ?_⟩
  by_cases ha : a ∈ D
  · rw [maskEntireKernel_apply _ _ _ _ ha]
    exact h a ha
  · rw [maskEntireKernel_off _ _ _ _ ha]
    simp

set_option maxHeartbeats 2200000 in
theorem single_analytic_control_all_finite_budgets
    (S : Set (X × Y)) (hS : AnalyticSet S) (hd : physicalRepairDepth S ≠ ⊤)
    (x₀ : X) (y₀ : Y) (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π₀ : Measure (X × Y)) [IsFiniteMeasure π₀] (hπ₀ : ∀ᵐ z ∂π₀, z ∈ S) :
    ∃ C : Measure (X × Y), IsFiniteMeasure C ∧ π₀ ≪ C ∧ (∀ᵐ z ∂C, z ∈ S) ∧
      (∃ K : ℕ → Set (X × Y), (∀ n, IsCompact (K n) ∧ K n ⊆ S) ∧ C (⋃ n, K n)ᶜ = 0) ∧
      ∀ (α : Kernel A X) (β : Kernel A Y),
        (∀ a, IsFiniteMeasure (α a)) → (∀ a, IsFiniteMeasure (β a)) →
        (∀ a, α a ≪ μ) → (∀ a, β a ≪ ν) →
        ∀ p : PointwiseFiniteBandPlan S C α β, ∃ ρ : PointwiseFiniteBandPlan S C α β,
        ∃ U : Set (A × X), ∃ V : Set (A × Y),
        MeasurableSet U ∧ MeasurableSet V ∧ ∀ a,
        letI := p.finite a; letI := ρ.finite a
        (∀ (q : Measure (X × Y)) [IsFiniteMeasure q], q.fst ≤ α a → q.snd ≤ β a →
              (∀ᵐ z ∂q, z ∈ S) → q univ ≤ ρ.law a univ) ∧
        α a ((fun z => (a,z)) ⁻¹' U) + β a ((fun z => (a,z)) ⁻¹' V) = ρ.law a univ ∧
        ((ρ.law a).toSignedMeasure - (p.law a).toSignedMeasure).totalVariation univ ≤
            (2*physicalRepairDepth S+1)*(ρ.law a univ-p.law a univ) := by
  classical
  obtain ⟨C,hCF,hπ₀C,hCS,hKC,hMain⟩ :=
    single_analytic_control_all_borel_budgets (A:=A) S hS hd x₀ y₀ μ ν π₀ hπ₀
  refine ⟨C,hCF,hπ₀C,hCS,hKC,?_⟩
  intro α β hαF hβF hα hβ p
  let D (n : ℕ) := {a : A | α a univ ≤ (n : ℝ≥0∞) ∧ β a univ ≤ (n : ℝ≥0∞)}
  have hD (n : ℕ) : MeasurableSet (D n) :=
    (measurableSet_le (α.measurable_coe MeasurableSet.univ) measurable_const).inter
      (measurableSet_le (β.measurable_coe MeasurableSet.univ) measurable_const)
  have hEx (a : A) : ∃ n, a ∈ D n := by
    let _ := hαF a
    let _ := hβF a
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (max_ne_top (measure_ne_top _ _) (measure_ne_top _ _) :
      max (α a univ) (β a univ) ≠ ⊤)
    exact ⟨n, (le_max_left _ _).trans hn.le,(le_max_right _ _).trans hn.le⟩
  let an (n : ℕ) := maskEntireKernel (D n) (hD n) α
  let bn (n : ℕ) := maskEntireKernel (D n) (hD n) β
  let pn (n : ℕ) := maskEntireKernel (D n) (hD n) p.law
  have haF (n : ℕ) : IsFiniteKernel (an n) :=
    maskEntireKernel_finite _ _ _ n (by simp) (fun _ h => h.1)
  have hbF (n : ℕ) : IsFiniteKernel (bn n) :=
    maskEntireKernel_finite _ _ _ n (by simp) (fun _ h => h.2)
  have hpF (n : ℕ) : IsFiniteKernel (pn n) :=
    maskEntireKernel_finite _ _ _ n (by simp) (fun a h => by
      have he := p.first_le a univ
      rw [Measure.fst_univ] at he
      exact he.trans h.1)
  have hReady (n : ℕ) : ∃ P : BorelBandPlan S C (an n) (bn n), P.law = pn n := by
    refine ⟨⟨pn n,hpF n,?_,?_,?_,?_⟩,rfl⟩ <;> intro a
    · by_cases ha : a ∈ D n
      · simpa only [an,pn,maskEntireKernel_apply _ _ _ _ ha] using p.first_le a
      · simp only [an,pn,maskEntireKernel_off _ _ _ _ ha,Measure.fst_zero,le_rfl]
    · by_cases ha : a ∈ D n
      · simpa only [bn,pn,maskEntireKernel_apply _ _ _ _ ha] using p.second_le a
      · simp only [bn,pn,maskEntireKernel_off _ _ _ _ ha,Measure.snd_zero,le_rfl]
    · by_cases ha : a ∈ D n
      · simpa only [pn,maskEntireKernel_apply _ _ _ _ ha] using p.legal a
      · simp only [pn,maskEntireKernel_off _ _ _ _ ha,ae_zero,Filter.eventually_bot]
    · by_cases ha : a ∈ D n
      · simpa only [pn,maskEntireKernel_apply _ _ _ _ ha] using p.band a
      · simp only [pn,maskEntireKernel_off _ _ _ _ ha,Measure.AbsolutelyContinuous.zero]
  choose P hP using hReady
  have haM (n : ℕ) (a : A) : an n a ≪ μ := by
    by_cases ha : a ∈ D n
    · simpa only [an,maskEntireKernel_apply _ _ _ _ ha] using hα a
    · simp only [an,maskEntireKernel_off _ _ _ _ ha,Measure.AbsolutelyContinuous.zero]
  have hbM (n : ℕ) (a : A) : bn n a ≪ ν := by
    by_cases ha : a ∈ D n
    · simpa only [bn,maskEntireKernel_apply _ _ _ _ ha] using hβ a
    · simp only [bn,maskEntireKernel_off _ _ _ _ ha,Measure.AbsolutelyContinuous.zero]
  let _ (n : ℕ) := haF n
  let _ (n : ℕ) := hbF n
  choose Q U V hU hV hQ using fun n => hMain (an n) (bn n) (haM n) (hbM n) (P n)
  let i := firstDomain D hEx
  have hi : Measurable i := measurable_first_domain D hD hEx
  let K : Kernel A (X × Y) :=
    ⟨fun a => (Q (i a)).law a,measurable_countable_branch i hi (fun n a => (Q n).law a)
      (fun n => (Q n).law.measurable)⟩
  have hK (a : A) : K a = (Q (i a)).law a := rfl
  have hIa (a : A) : a ∈ D (i a) := firstDomain_mem D hEx a
  have hKa (a : A) : an (i a) a = α a := maskEntireKernel_apply _ _ _ _ (hIa a)
  have hKb (a : A) : bn (i a) a = β a := maskEntireKernel_apply _ _ _ _ (hIa a)
  have hKp (a : A) : (P (i a)).law a = p.law a := by
    rw [hP]
    exact maskEntireKernel_apply _ _ _ _ (hIa a)

  let WX := ⋃ n, U n ∩ {w : A × X | i w.1 = n}
  let WY := ⋃ n, V n ∩ {w : A × Y | i w.1 = n}
  have hWX : MeasurableSet WX :=
    MeasurableSet.iUnion fun n => (hU n).inter ((hi.comp measurable_fst) (measurableSet_singleton n))
  have hWY : MeasurableSet WY :=
    MeasurableSet.iUnion fun n => (hV n).inter ((hi.comp measurable_fst) (measurableSet_singleton n))
  have hWeX (a : A) : ((fun z => (a,z)) ⁻¹' WX) = ((fun z => (a,z)) ⁻¹' U (i a)) := by
    ext z
    change ((a,z) ∈ ⋃ n, U n ∩ {w : A × X | i w.1 = n}) ↔ (a,z) ∈ U (i a)
    constructor
    · intro h
      obtain ⟨n,hn,he⟩ := Set.mem_iUnion.mp h
      exact (show i a = n from he) ▸ hn
    · intro h
      exact Set.mem_iUnion.mpr ⟨i a,h,rfl⟩
  have hWeY (a : A) : ((fun z => (a,z)) ⁻¹' WY) = ((fun z => (a,z)) ⁻¹' V (i a)) := by
    ext z
    change ((a,z) ∈ ⋃ n, V n ∩ {w : A × Y | i w.1 = n}) ↔ (a,z) ∈ V (i a)
    constructor
    · intro h
      obtain ⟨n,hn,he⟩ := Set.mem_iUnion.mp h
      exact (show i a = n from he) ▸ hn
    · intro h
      exact Set.mem_iUnion.mpr ⟨i a,h,rfl⟩
  have hKF (a : A) : IsFiniteMeasure (K a) := by
    rw [hK]
    let _ := (Q (i a)).finite
    infer_instance
  refine ⟨⟨K,hKF,
     fun a => by rw [hK,← hKa]; exact (Q (i a)).first_le a,
     fun a => by rw [hK,← hKb]; exact (Q (i a)).second_le a,
     fun a => by rw [hK]; exact (Q (i a)).legal a,
     fun a => by rw [hK]; exact (Q (i a)).band a⟩,
     WX,WY,hWX,hWY,?_⟩
  intro a
  have h := hQ (i a) a
  have h1 : ∀ (q : Measure (X × Y)) [IsFiniteMeasure q], q.fst ≤ α a → q.snd ≤ β a →
        (∀ᵐ z ∂q, z ∈ S) → q univ ≤ K a univ := by
    simpa only [hKa,hKb,hK] using h.1
  have h2 : α a ((fun z => (a,z)) ⁻¹' WX) + β a ((fun z => (a,z)) ⁻¹' WY) = K a univ := by
    simpa only [hKa,hKb,hK,hWeX,hWeY] using h.2.1
  refine ⟨h1,h2,?_⟩
  simpa only [hKp,hK] using h.2.2

end ArbitraryFiniteBudgetParameters
#print axioms single_analytic_control_all_finite_budgets

section CanonicalBudgetDomain
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]
    [PolishSpace X] [PolishSpace Y]

/-- The input is the actual pair of budgets, with a Boolean request to
retain the prescribed starting plan. The Boolean may always be false. -/
abbrev ControlBudgetDomain (μ : Measure X) (ν : Measure Y) (π₀ : Measure (X × Y)) :=
  { z : (Measure X × Measure Y) × Bool //
    IsFiniteMeasure z.1.1 ∧ IsFiniteMeasure z.1.2 ∧ z.1.1 ≪ μ ∧ z.1.2 ≪ ν ∧
      (z.2 = true → π₀.fst ≤ z.1.1 ∧ π₀.snd ≤ z.1.2) }

set_option maxHeartbeats 2200000 in
theorem one_control_for_all_priors_exact
    (S : Set (X × Y)) (hS : AnalyticSet S) (hd : physicalRepairDepth S ≠ ⊤)
    (x₀ : X) (y₀ : Y) (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π₀ : Measure (X × Y)) [IsFiniteMeasure π₀] (hπ₀ : ∀ᵐ z ∂π₀, z ∈ S) :
    ∃ C : Measure (X × Y), IsFiniteMeasure C ∧ π₀ ≪ C ∧ (∀ᵐ z ∂C, z ∈ S) ∧
      (∃ K : ℕ → Set (X × Y), (∀ n, IsCompact (K n) ∧ K n ⊆ S) ∧ C (⋃ n, K n)ᶜ = 0) ∧
      ∃ solution : Kernel (ControlBudgetDomain μ ν π₀) (X × Y), ∀ a,
        ∃ h : IsFiniteMeasure (solution a), letI := h
        let α := a.val.1.1
        let β := a.val.1.2
        (solution a).fst ≤ α ∧ (solution a).snd ≤ β ∧
        (∀ᵐ z ∂solution a, z ∈ S) ∧ solution a ≪ C ∧
        (∀ (q : Measure (X × Y)) [IsFiniteMeasure q],
          q.fst ≤ α → q.snd ≤ β → (∀ᵐ z ∂q, z ∈ S) → q univ ≤ solution a univ) ∧
        (a.val.2 = true →
          ((solution a).toSignedMeasure - π₀.toSignedMeasure).totalVariation univ ≤
             (2*physicalRepairDepth S+1)*(solution a univ-π₀ univ)) := by
  let A := ControlBudgetDomain μ ν π₀
  obtain ⟨C,hC,hπC,hCS,hKC,hAll⟩ :=
    single_analytic_control_all_finite_budgets (A:=A) S hS hd x₀ y₀ μ ν π₀ hπ₀
  let α : Kernel A X :=
    ⟨fun a => a.val.1.1,measurable_fst.comp (measurable_fst.comp measurable_subtype_coe)⟩
  let β : Kernel A Y :=
    ⟨fun a => a.val.1.2,measurable_snd.comp (measurable_fst.comp measurable_subtype_coe)⟩
  let p : Kernel A (X × Y) := by
    let s : Set A := {a | a.val.2 = true}
    have hs : MeasurableSet s := (measurable_snd.comp measurable_subtype_coe) (measurableSet_singleton true)
    exact ⟨fun a => if a ∈ s then π₀ else 0,measurable_const.ite hs measurable_const⟩
  have hp1 (a : A) (ha : a.val.2 = true) : p a = π₀ := ite_eq_left ha
  have hp0 (a : A) (ha : a.val.2 ≠ true) : p a = 0 := ite_eq_right ha
  let P : PointwiseFiniteBandPlan S C α β := by
    refine ⟨p,?_,?_,?_,?_,?_⟩ <;> intro a <;> by_cases h : a.val.2 = true
    · rw [hp1 a h]; infer_instance
    · rw [hp0 a h]; infer_instance
    · rw [hp1 a h]; exact (a.property.2.2.2.2 h).1
    · rw [hp0 a h,Measure.fst_zero]; exact bot_le
    · rw [hp1 a h]; exact (a.property.2.2.2.2 h).2
    · rw [hp0 a h,Measure.snd_zero]; exact bot_le
    · rwa [hp1 a h]
    · rw [hp0 a h]; simp
    · rwa [hp1 a h]
    · rw [hp0 a h]; exact Measure.AbsolutelyContinuous.zero _
  obtain ⟨ρ,_,_,_,_,hρ⟩ := hAll α β (fun a => a.property.1) (fun a => a.property.2.1)
    (fun a => a.property.2.2.1) (fun a => a.property.2.2.2.1) P
  refine ⟨C,hC,hπC,hCS,hKC,ρ.law,fun a => ⟨ρ.finite a,ρ.first_le a,ρ.second_le a,
    ρ.legal a,ρ.band a,(hρ a).1,?_⟩⟩
  intro h
  simpa only [show P.law = p from rfl,hp1 a h] using (hρ a).2.2

end CanonicalBudgetDomain
#print axioms one_control_for_all_priors_exact

end InvariantsUniversality.Transport.SharpRepair
