module
public import ConditionalRead
public import ProductMonge
import all ProductMonge
import all ConditionalRead
public import SharpRepairBandPreservingStep
import all SharpRepairPhysicalAccount
import all SharpRepairParametricBorelAccount
public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import SharpRepairOneControl

public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.ComputedObstruction

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]
    [PolishSpace X] [PolishSpace Y]

omit [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y] [PolishSpace X] [PolishSpace Y] in
theorem complete_subplan_by_physical_residual
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : Measure (X × Y)) [IsFiniteMeasure p] (hx : p.fst ≤ μ) (hy : p.snd ≤ ν) :
    ∃ Q : Measure (X × Y), ∃ (_ : IsProbabilityMeasure Q),
      p ≤ Q ∧ Q.fst = μ ∧ Q.snd = ν := by
  let a := μ-p.fst
  let b := ν-p.snd
  have hx' : a+p.fst = μ := Measure.sub_add_cancel_of_le hx
  have hy' : b+p.snd = ν := Measure.sub_add_cancel_of_le hy
  have hM : a univ = b univ := by
    change (μ-p.fst) univ = (ν-p.snd) univ
    have hμV : μ univ = 1 := measure_univ
    have hνV : ν univ = 1 := measure_univ
    rw [Measure.sub_apply MeasurableSet.univ hx, Measure.sub_apply MeasurableSet.univ hy,
      hμV,hνV,Measure.fst_univ,Measure.snd_univ]
  by_cases hz : a univ = 0
  · have ha : a = 0 := Measure.measure_univ_eq_zero.mp hz
    have hb : b = 0 := Measure.measure_univ_eq_zero.mp (hM.symm.trans hz)
    have hf : p.fst = μ := by simpa only [ha,zero_add] using hx'
    have hg : p.snd = ν := by simpa only [hb,zero_add] using hy'
    exact ⟨p,⟨by rw [← Measure.fst_univ,hf,measure_univ]⟩,le_rfl,hf,hg⟩
  · let t := (a univ)⁻¹
    let j := t • (a.prod b)
    let Q := p+j
    have nottop : a univ ≠ ⊤ := measure_ne_top _ _
    have hJx : j.fst = a := by
      change (t • (a.prod b)).map Prod.fst = _
      rw [Measure.map_smul t measurable_fst.aemeasurable,Measure.map_fst_prod,smul_smul,← hM]
      exact (congrArg (fun c : ℝ≥0∞ => c • a) (ENNReal.inv_mul_cancel hz nottop)).trans (one_smul _ _)
    have hJy : j.snd = b := by
      change (t • (a.prod b)).map Prod.snd = _
      rw [Measure.map_smul t measurable_snd.aemeasurable,Measure.map_snd_prod,smul_smul]
      exact (congrArg (fun c : ℝ≥0∞ => c • b) (ENNReal.inv_mul_cancel hz nottop)).trans (one_smul _ _)
    have hQx : Q.fst = μ := by
      rw [show Q = _ from rfl,Measure.fst_add,hJx,add_comm]
      exact hx'
    have hQy : Q.snd = ν := by
      rw [show Q = _ from rfl,Measure.snd_add,hJy,add_comm]
      exact hy'
    refine ⟨Q,⟨by rw [← Measure.fst_univ,hQx,measure_univ]⟩,?_ ,hQx,hQy⟩
    intro s
    rw [show Q = _ from rfl,Measure.add_apply]
    exact le_self_add

theorem finite_depth_borel_test_has_best_coupling
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (R : Set (X × Y)) (hR : MeasurableSet R) (hRA : AnalyticSet R)
    (hd : SharpRepair.physicalRepairDepth R ≠ ⊤) :
    ∃ Q : Measure (X × Y), ∃ (_ : IsProbabilityMeasure Q),
      Q.fst = μ ∧ Q.snd = ν ∧
      ∀ (P : Measure (X × Y)) [IsProbabilityMeasure P], P.fst = μ → P.snd = ν → P R ≤ Q R := by
  let _ : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let _ : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  let x₀ : X := Classical.choice inferInstance
  let y₀ : Y := Classical.choice inferInstance
  obtain ⟨C,_,_,_,_,f,hf⟩ := SharpRepair.one_control_for_all_priors_exact R hRA hd x₀ y₀ μ ν 0
    (by simp)
  let a : SharpRepair.ControlBudgetDomain μ ν 0 :=
    ⟨((μ,ν),false),inferInstance,inferInstance,Measure.AbsolutelyContinuous.rfl,
      Measure.AbsolutelyContinuous.rfl,fun h => Bool.noConfusion h⟩
  obtain ⟨hp, hpx, hpy,hpR,_,hMax,_⟩ := hf a
  let _ := hp
  obtain ⟨Q,hQ,hpQ,hQx,hQy⟩ := complete_subplan_by_physical_residual μ ν (f a) hpx hpy
  refine ⟨Q,hQ,hQx,hQy,?_⟩
  intro P hP hPx hPy
  have hpRF : f a R = f a univ := measure_congr (Filter.eventuallyEqSet_univ.2 hpR)
  have hPmass := hMax (P.restrict R)
    ((Measure.fst_mono Measure.restrict_le_self).trans_eq hPx)
    ((Measure.snd_mono Measure.restrict_le_self).trans_eq hPy) (ae_restrict_mem hR)
  rw [Measure.restrict_apply_univ] at hPmass
  exact hPmass.trans (hpRF ▸ hpQ R)

#print axioms finite_depth_borel_test_has_best_coupling
end InvariantsUniversality.Transport.ComputedObstruction

public section
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.ComputedObstruction

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

noncomputable def realObservation (μ : Measure X) (q : X → ℝ) :=
  μ.map (fun x => (q x,x))

instance (μ : Measure X) [IsFiniteMeasure μ] (q : X → ℝ) :
    IsFiniteMeasure (realObservation μ q) := by
  unfold realObservation
  infer_instance

noncomputable def conditionalSingletonMass (K : Kernel ℝ X) (z : ℝ × X) : ℝ≥0∞ :=
  K z.1 {z.2}

omit [Nonempty X] in
theorem conditionalSingletonMass_measurable (K : Kernel ℝ X) [IsSFiniteKernel K] :
    Measurable (conditionalSingletonMass K) := by
  let D : Set ((ℝ × X) × X) := {w | w.1.2 = w.2}
  have hD : MeasurableSet D := measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_snd
  let J : Kernel (ℝ × X) X := K.comap Prod.fst measurable_fst
  have h := Kernel.measurable_kernel_prodMk_left (κ:=J) hD
  convert h using 1
  funext z
  rw [Kernel.comap_apply]
  have he : Prod.mk z ⁻¹' D = {z.2} := by ext x; simp [D,eq_comm]
  rw [he]
  rfl

noncomputable def oneConditionalAtomTest (μ : Measure X) [IsFiniteMeasure μ] (q : X → ℝ) :=
  {x | 0 < conditionalSingletonMass (realObservation μ q).condKernel (q x,x)}

theorem measurableSet_oneConditionalAtomTest
    (μ : Measure X) [IsFiniteMeasure μ] (q : X → ℝ) (hq : Measurable q) :
    MeasurableSet (oneConditionalAtomTest μ q) :=
  measurableSet_lt measurable_const
    ((conditionalSingletonMass_measurable (realObservation μ q).condKernel).comp (hq.prodMk measurable_id))

omit [Nonempty X] in
private theorem countable_positive_singletons (μ : Measure X) [IsFiniteMeasure μ] :
    {x | 0 < μ {x}}.Countable := by
  have he (x : X) : {y : X | id y = x} = {x} := by ext y; simp
  simpa only [he] using (Measure.countable_meas_level_set_pos (μ:=μ) (g:=id) measurable_id)

theorem countable_atomTest_in_single_fibre
    (μ : Measure X) [IsFiniteMeasure μ] (q : X → ℝ) (t : ℝ) :
    (oneConditionalAtomTest μ q ∩ {x | q x = t}).Countable := by
  apply Set.Countable.mono _ (countable_positive_singletons ((realObservation μ q).condKernel t))
  intro x h
  obtain ⟨hx,hq⟩ := h
  change 0 < (realObservation μ q).condKernel (q x) {x} at hx
  rwa [hq] at hx

set_option maxHeartbeats 1000000 in
theorem thin_set_outside_atomTest_null
    (μ : Measure X) [IsFiniteMeasure μ] (q : X → ℝ) (hq : Measurable q)
    (B : Set X) (hB : MeasurableSet B) (hThin : ∀ t, (B ∩ {x | q x = t}).Countable) :
    μ (B \ oneConditionalAtomTest μ q) = 0 := by
  let ρ := realObservation μ q
  let K := ρ.condKernel
  let H : Set (ℝ × X) := {z | z.2 ∈ B ∧ q z.2 = z.1 ∧ conditionalSingletonMass K z = 0}
  have hH : MeasurableSet H :=
    (measurable_snd hB).inter ((measurableSet_eq_fun (hq.comp measurable_snd) measurable_fst).inter
      (measurableSet_eq_fun (conditionalSingletonMass_measurable K) measurable_const))
  have hz (t : ℝ) : K t (Prod.mk t ⁻¹' H) = 0 := by
    let P := Prod.mk t ⁻¹' H
    have hsub : P ⊆ B ∩ {x | q x = t} := by intro x h; exact ⟨h.1,h.2.1⟩
    have hp : P.Countable := Set.Countable.mono hsub (hThin t)
    have he : P = ⋃ x ∈ P, ({x} : Set X) := (Set.biUnion_of_singleton P).symm
    change K t P = 0
    rw [he]
    exact (measure_biUnion_null_iff hp).2 (fun x hx => hx.2.2)
  have hρ : ρ H = 0 := by
    have he : ρ.fst ⊗ₘ K = ρ := ρ.disintegrate K
    rw [← he, Measure.compProd_apply hH]
    simp only [hz,lintegral_zero]
  have hpre : (fun x : X => (q x,x)) ⁻¹' H = B \ oneConditionalAtomTest μ q := by
    ext x
    change (x ∈ B ∧ q x = q x ∧ conditionalSingletonMass K (q x,x) = 0) ↔
      (x ∈ B ∧ ¬ 0 < conditionalSingletonMass K (q x,x))
    simp only [not_lt,nonpos_iff_eq_zero,true_and]
  change (μ.map (fun x => (q x,x))) H = 0 at hρ
  have hm : Measurable (fun x : X => (q x,x)) := hq.prodMk measurable_id
  rwa [Measure.map_apply hm hH,hpre] at hρ

def observedEventuallyEqual (q : ℕ → X → ℝ) (x y : X) : Prop := ∃ n, q n x = q n y

omit [StandardBorelSpace X] [Nonempty X] in
theorem measurableSet_observedEventuallyEqual (q : ℕ → X → ℝ) (hq : ∀ n, Measurable (q n)) :
    MeasurableSet {z : X × X | observedEventuallyEqual q z.1 z.2} := by
  have he : {z : X × X | observedEventuallyEqual q z.1 z.2} = ⋃ n, {z : X × X | q n z.1 = q n z.2} := by
    ext z
    simp only [observedEventuallyEqual,Set.mem_iUnion]
    rfl
  rw [he]
  exact MeasurableSet.iUnion (fun n => measurableSet_eq_fun
    ((hq n).comp measurable_fst) ((hq n).comp measurable_snd))

/-- The actual Borel domain attaining the largest mass whose intersections
with the eventual-equality classes are countable. -/
noncomputable def computedThinCarrier (μ : Measure X) [IsFiniteMeasure μ] (q : ℕ → X → ℝ) : Set X :=
  ⋂ n, oneConditionalAtomTest μ (q n)

set_option maxHeartbeats 1000000 in
theorem computedThinCarrier_maximal
    (μ : Measure X) [IsFiniteMeasure μ] (q : ℕ → X → ℝ)
    (hq : ∀ n, Measurable (q n)) :
    let D := computedThinCarrier μ q
    MeasurableSet D ∧ (∀ x, (D ∩ {y | observedEventuallyEqual q y x}).Countable) ∧
    ∀ B : Set X, MeasurableSet B → (∀ x, (B ∩ {y | observedEventuallyEqual q y x}).Countable) →
      μ (B \ D) = 0 ∧ μ B ≤ μ D := by
  intro D
  refine ⟨MeasurableSet.iInter (fun n => measurableSet_oneConditionalAtomTest μ _ (hq n)),?_,?_⟩
  · intro x
    have he : D ∩ {y | observedEventuallyEqual q y x} =
        ⋃ n, D ∩ {y | q n y = q n x} := by
      ext y
      simp only [Set.mem_inter_iff,observedEventuallyEqual,Set.mem_iUnion]
      exact ⟨fun ⟨h,n,hn⟩ => ⟨n,h,hn⟩,fun ⟨n,h,hn⟩ => ⟨h,n,hn⟩⟩
    rw [he]
    apply Set.countable_iUnion
    intro n
    have hsub : D ∩ {y | q n y = q n x} ⊆ oneConditionalAtomTest μ (q n) ∩ {y | q n y = q n x} := by
      intro y h
      exact ⟨Set.mem_iInter.mp h.1 n,h.2⟩
    exact Set.Countable.mono hsub (countable_atomTest_in_single_fibre μ (q n) (q n x))
  · intro B hB hb
    have hthin (n : ℕ) (t : ℝ) : (B ∩ {x | q n x = t}).Countable := by
      by_cases h : ∃ x, q n x = t
      · obtain ⟨x,hx⟩ := h
        have hsub : B ∩ {y | q n y = t} ⊆ B ∩ {y | observedEventuallyEqual q y x} := by
          intro y hy
          exact ⟨hy.1,n,hy.2.trans hx.symm⟩
        exact Set.Countable.mono hsub (hb x)
      · have he : {x | q n x = t} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx => h ⟨x,hx⟩)
        rw [he,Set.inter_empty]
        exact Set.countable_empty
    have hnull (n : ℕ) : μ (B \ oneConditionalAtomTest μ (q n)) = 0 :=
      thin_set_outside_atomTest_null μ (q n) (hq n) B hB (hthin n)
    have hD : μ (B \ D) = 0 := by
      refine measure_mono_null (t:=⋃ n, B \ oneConditionalAtomTest μ (q n)) ?_ (measure_iUnion_null hnull)
      intro x hx
      obtain ⟨n,hn⟩ : ∃ n, x ∉ oneConditionalAtomTest μ (q n) := by
        simpa only [D,computedThinCarrier,Set.mem_iInter,not_forall] using hx.2
      exact Set.mem_iUnion.mpr ⟨n,hx.1,hn⟩
    have hcut : B ≤ᵐ[μ] D := ae_le_set.mpr hD
    exact ⟨hD,measure_mono_ae hcut⟩

#print axioms computedThinCarrier_maximal

section LowerBound

private noncomputable def nativeConditionalRead {A : Type*} [MeasurableSpace A]
    (ρ : Measure (A × X)) : Kernel A X :=
  ⟨ConditionalRead.conditionalStandard ρ,ConditionalRead.measurable_conditionalStandard ρ⟩

private instance {A : Type*} [MeasurableSpace A] (ρ : Measure (A × X)) :
    IsMarkovKernel (nativeConditionalRead ρ) where
  isProbabilityMeasure a := ConditionalRead.conditionalStandard_isProbability ρ a

private theorem nativeConditionalRead_law {A : Type*} [MeasurableSpace A]
    (ρ : Measure (A × X)) [IsFiniteMeasure ρ] :
    ρ.fst ⊗ₘ nativeConditionalRead ρ = ρ := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht]
  exact ConditionalRead.conditionalStandard_rect ρ hs ht

theorem success_misses_borel_thin_carrier
    (μ : Measure X) [IsFiniteMeasure μ]
    (R : Set (X × X)) (hR : MeasurableSet R)
    (D : Set X) (hD : MeasurableSet D)
    (hThin : ∀ s, (D ∩ {x | (x,s) ∈ R}).Countable)
    (S : X → X) (U : X → ℝ) (hS : Measurable S) (hU : Measurable U)
    (hPair : μ.map (fun x => (S x,U x)) = (μ.map S).prod ConditionalRead.uniformReal) :
    μ {x | x ∈ D ∧ (x,S x) ∈ R} = 0 := by
  let ρ := ConditionalRead.observationLaw μ S
  let K := nativeConditionalRead ρ
  have hρS : ρ.fst = μ.map S := ConditionalRead.observationLaw_fst μ hS
  have hDiff : ∀ᵐ s ∂ρ.fst, NullSingletonClass (K s) := by
    rw [hρS]
    exact (ConditionalRead.conditional_diffuse_iff_independent_real μ hS).2 ⟨U,hU,hPair⟩
  let H : Set (X × X) := {z | z.2 ∈ D ∧ (z.2,z.1) ∈ R}
  have hH : MeasurableSet H := (measurable_snd hD).inter (measurable_swap hR)
  have hf : ∀ᵐ s ∂ρ.fst, K s (Prod.mk s ⁻¹' H) = 0 := by
    filter_upwards [hDiff] with s hs
    let _ := hs
    exact (hThin s).measure_zero (K s)
  have hNull : ρ H = 0 := by
    rw [← nativeConditionalRead_law ρ,Measure.compProd_apply hH]
    calc
      _ = ∫⁻ _ : X, 0 ∂ρ.fst := lintegral_congr_ae hf
      _ = 0 := lintegral_zero
  have hJ : Measurable (fun x : X => (S x,x)) := hS.prodMk measurable_id
  change (μ.map (fun x : X => (S x,x))) H = 0 at hNull
  rwa [Measure.map_apply hJ hH] at hNull

theorem computedThinCarrier_lower
    (μ : Measure X) [IsProbabilityMeasure μ] (q : ℕ → X → ℝ)
    (hq : ∀ n, Measurable (q n)) (S : X → X) (U : X → ℝ) (hS : Measurable S) (hU : Measurable U)
    (hPair : μ.map (fun x => (S x,U x)) = μ.prod ConditionalRead.uniformReal) :
    μ (computedThinCarrier μ q) ≤ μ {x | ¬ observedEventuallyEqual q x (S x)} := by
  have hSm : μ.map S = μ := by
    have h := congrArg (Measure.map Prod.fst) hPair
    have hme : Measurable (fun x : X => (S x,U x)) := hS.prodMk hU
    rw [Measure.map_map measurable_fst hme,Measure.map_fst_prod,measure_univ,one_smul] at h
    exact h
  have hPair' : μ.map (fun x => (S x,U x)) = (μ.map S).prod ConditionalRead.uniformReal :=
    by rw [hSm]; exact hPair
  have hD := computedThinCarrier_maximal μ q hq
  have hn := success_misses_borel_thin_carrier μ _ (measurableSet_observedEventuallyEqual q hq)
    _ hD.1 hD.2.1 S U hS hU hPair'
  refine measure_mono_ae (ae_le_set.mpr ?_)
  have he : computedThinCarrier μ q \ {x | ¬ observedEventuallyEqual q x (S x)} =
       {x | x ∈ computedThinCarrier μ q ∧ observedEventuallyEqual q x (S x)} := by
    ext x
    change (x ∈ computedThinCarrier μ q ∧ ¬ ¬ observedEventuallyEqual q x (S x)) ↔
      (x ∈ computedThinCarrier μ q ∧ observedEventuallyEqual q x (S x))
    simp only [not_not]
  rw [he]
  exact hn

end LowerBound
#print axioms computedThinCarrier_lower

section OneStratum
open InvariantsUniversality.Transport.SharpRepair

theorem diffuse_observation_after_discarding_conditional_atoms
    (μ η : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure η] (q : X → ℝ) (hq : Measurable q)
    (hη : η ≪ μ) (hNo : ∀ᵐ x ∂η, x ∉ oneConditionalAtomTest μ q) :
    ∀ᵐ t ∂η.map q, NullSingletonClass
      (ConditionalRead.conditionalStandard (ConditionalRead.observationLaw η q) t) := by
  let ρ := realObservation μ q
  let τ := ConditionalRead.observationLaw η q
  let K := ρ.condKernel
  let J := nativeConditionalRead τ
  let F (x : X) := (q x,x)
  have hF : Measurable F := hq.prodMk measurable_id
  have hτ : τ ≪ ρ := by
    change η.map F ≪ μ.map F
    refine Measure.AbsolutelyContinuous.mk (fun s hs hz => ?_)
    simp only [Measure.map_apply hF hs] at hz ⊢
    exact hη hz
  have hJ : ∀ᵐ t ∂τ.fst, J t ≪ K t := by
    apply markov_kernel_ac_of_pair τ.fst ρ.fst J K
    rwa [nativeConditionalRead_law τ,ρ.disintegrate K]
  let H : Set (ℝ × X) := {z | q z.2 = z.1 ∧ conditionalSingletonMass K z = 0}
  have hH : MeasurableSet H :=
    (measurableSet_eq_fun (hq.comp measurable_snd) measurable_fst).inter
      (measurableSet_eq_fun (conditionalSingletonMass_measurable K) measurable_const)
  have hs : ∀ᵐ z ∂τ, z ∈ H := by
    change ∀ᵐ z ∂η.map F, z ∈ H
    apply (ae_map_iff hF.aemeasurable hH).mpr
    filter_upwards [hNo] with x hx
    exact ⟨rfl,nonpos_iff_eq_zero.mp (not_lt.mp hx)⟩
  rw [← nativeConditionalRead_law τ] at hs
  have hJH := Measure.ae_ae_of_ae_compProd hs
  have hbase : τ.fst = η.map q := ConditionalRead.observationLaw_fst η hq
  rw [← hbase]
  filter_upwards [hJ,hJH] with t ht hsub
  refine ⟨fun x => ?_⟩
  by_cases hx : (t,x) ∈ H
  · exact ht hx.2
  · have he : J t ((fun y : X => (t,y)) ⁻¹' H)ᶜ = 0 := ae_iff.mp hsub
    exact measure_mono_null (Set.singleton_subset_iff.mpr hx) he

end OneStratum
#print axioms diffuse_observation_after_discarding_conditional_atoms

section ConditionalSplit

set_option maxHeartbeats 1200000 in
theorem preserving_observation_split_of_diffuse
    (η : Measure X) [IsProbabilityMeasure η] (q : X → ℝ) (hq : Measurable q)
    (hDiff : ∀ᵐ t ∂η.map q, NullSingletonClass
      (ConditionalRead.conditionalStandard (ConditionalRead.observationLaw η q) t)) :
    ∃ S : X → X, ∃ U : X → ℝ, Measurable S ∧ Measurable U ∧
      η.map (fun x => (S x,U x)) = η.prod ConditionalRead.uniformReal ∧
      ∀ᵐ x ∂η, q (S x) = q x := by
  obtain ⟨W,hW,hWlaw⟩ := (ConditionalRead.conditional_diffuse_iff_independent_real η hq).1 hDiff
  let u := ConditionalRead.uniformReal
  obtain ⟨f,hf,hflaw⟩ := ConditionalRead.exists_uniform_sample (u.prod u)
  let ρ := ConditionalRead.observationLaw η q
  obtain ⟨T,hT,hTlaw⟩ := ConditionalRead.exists_standardBorel_replay ρ
  have hρfst : ρ.fst = η.map q := ConditionalRead.observationLaw_fst η hq
  let G (x : X) := (q x, f (W x))
  have hG : Measurable G := hq.prodMk (hf.comp hW)
  have hGlaw : η.map G = (η.map q).prod (u.prod u) := by
    change η.map (Prod.map (id : ℝ → ℝ) f ∘ fun x => (q x,W x)) = _
    rw [← Measure.map_map (measurable_id.prodMap hf) (hq.prodMk hW),hWlaw,
      ← Measure.map_prod_map _ _ measurable_id hf,Measure.map_id,hflaw]
  let e : ((ℝ × ℝ) × ℝ) ≃ᵐ (ℝ × (ℝ × ℝ)) := MeasurableEquiv.prodAssoc
  let I := e.symm ∘ G
  have hI : Measurable I := e.symm.measurable.comp hG
  have hIlaw : η.map I = ((η.map q).prod u).prod u := by
    change η.map (e.symm ∘ G) = _
    have hAssoc : (((η.map q).prod u).prod u).map e = (η.map q).prod (u.prod u) := Measure.prodAssoc_prod
    rw [← Measure.map_map e.symm.measurable hG,hGlaw,← hAssoc]
    change (((η.map q).prod u).prod u |>.map e).map e.symm = _
    rw [Measure.map_map e.symm.measurable e.measurable]
    have he : (e.symm ∘ e) = id := funext e.symm_apply_apply
    rw [he,Measure.map_id]
  let P (z : ℝ × ℝ) := (z.1,T z)
  have hP : Measurable P := measurable_fst.prodMk hT
  let J := Prod.map P (id : ℝ → ℝ) ∘ I
  have hJ : Measurable J := (hP.prodMap measurable_id).comp hI
  have hJlaw : η.map J = ρ.prod u := by
    change η.map (Prod.map P (id : ℝ → ℝ) ∘ I) = _
    rw [← Measure.map_map (hP.prodMap measurable_id) hI,hIlaw,
      ← Measure.map_prod_map _ _ hP measurable_id,Measure.map_id,← hρfst,hTlaw]
  let S (x : X) := T (q x,(f (W x)).1)
  let U (x : X) := (f (W x)).2
  have hS : Measurable S :=
    hT.comp (hq.prodMk (measurable_fst.comp (hf.comp hW)))
  have hU : Measurable U := measurable_snd.comp (hf.comp hW)
  have hρsnd : ρ.map Prod.snd = η := by
    change (η.map (fun x => (q x,x))).map Prod.snd = _
    have h : Measurable (fun x : X => (q x,x)) := hq.prodMk measurable_id
    rw [Measure.map_map measurable_snd h]
    change η.map id = _
    exact Measure.map_id
  refine ⟨S,U,hS,hU,?_,?_⟩
  · change η.map (Prod.map Prod.snd (id : ℝ → ℝ) ∘ J) = _
    rw [← Measure.map_map (measurable_snd.prodMap measurable_id) hJ,hJlaw,
      ← Measure.map_prod_map _ _ measurable_snd measurable_id,Measure.map_id,hρsnd]
  · let A : Set (ℝ × X) := {z | q z.2 = z.1}
    have hA : MeasurableSet A := measurableSet_eq_fun (hq.comp measurable_snd) measurable_fst
    have hρ : ∀ᵐ z ∂ρ, z ∈ A := by
      have h : Measurable (fun x : X => (q x,x)) := hq.prodMk measurable_id
      change ∀ᵐ z ∂η.map (fun x : X => (q x,x)), z ∈ A
      exact (ae_map_iff h.aemeasurable hA).mpr (ae_of_all _ fun x => rfl)
    have hm : (η.map J).map Prod.fst = ρ := by
      rw [hJlaw,Measure.map_fst_prod,measure_univ,one_smul]
    have he : ∀ᵐ z ∂(η.map J).map Prod.fst, z ∈ A := by rwa [hm]
    have ht := ae_of_ae_map measurable_fst.aemeasurable he
    exact ae_of_ae_map hJ.aemeasurable ht

end ConditionalSplit
#print axioms preserving_observation_split_of_diffuse


section PhysicalPartReplay

omit [StandardBorelSpace X] [Nonempty X] in
theorem scale_back_physical_part
    (m : Measure X) [IsFiniteMeasure m] (Good : X → (X × ℝ) → Prop)
    (h : ∀ η : Measure X, ∀ (_ : IsProbabilityMeasure η), η ≪ m →
      ∃ F : X → X × ℝ, Measurable F ∧ η.map F = η.prod ConditionalRead.uniformReal ∧
        ∀ᵐ x ∂η, Good x (F x)) :
    ∃ F : X → X × ℝ, Measurable F ∧ m.map F = m.prod ConditionalRead.uniformReal ∧
      ∀ᵐ x ∂m, Good x (F x) := by
  classical
  by_cases hz : m univ = 0
  · have hm : m = 0 := Measure.measure_univ_eq_zero.mp hz
    let F : X → X × ℝ := fun x => (x,0)
    refine ⟨F,measurable_id.prodMk measurable_const,?_,?_⟩ <;> simp [hm]
  · let t := m univ
    let η := t⁻¹ • m
    have ht : t ≠ ⊤ := measure_ne_top _ _
    have he : t • η = m := by
      change t • (t⁻¹ • m) = m
      rw [smul_smul,ENNReal.mul_inv_cancel hz ht,one_smul]
    have hprob : IsProbabilityMeasure η := ⟨by
      change (t⁻¹ • m) univ = _
      rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hz ht]⟩
    have hac : η ≪ m := by
      refine Measure.AbsolutelyContinuous.mk (fun s _ hs => ?_)
      change (t⁻¹ • m) s = 0
      rw [Measure.smul_apply,hs,smul_zero]
    obtain ⟨F,hF,hFη,hGood⟩ := h η hprob hac
    refine ⟨F,hF,?_ ,?_⟩
    · calc
        m.map F = (t • η).map F := congrArg (Measure.map F) he.symm
        _ = t • η.map F := Measure.map_smul t hF.aemeasurable
        _ = t • η.prod ConditionalRead.uniformReal := congrArg (fun ν : Measure (X × ℝ) => t • ν) hFη
        _ = (t • η).prod ConditionalRead.uniformReal := (Measure.prod_smul_left t).symm
        _ = m.prod ConditionalRead.uniformReal := congrArg (fun ν => ν.prod ConditionalRead.uniformReal) he
    · rw [← he]
      exact Measure.ae_smul_measure hGood t

theorem piece_preserving_failed_atom_test
    (μ : Measure X) [IsFiniteMeasure μ] (q : X → ℝ) (hq : Measurable q)
    (B : Set X) (hB : MeasurableSet B) (ha : B ⊆ (oneConditionalAtomTest μ q)ᶜ) :
    ∃ F : X → X × ℝ, Measurable F ∧
      (μ.restrict B).map F = (μ.restrict B).prod ConditionalRead.uniformReal ∧
      ∀ᵐ x ∂μ.restrict B, q (F x).1 = q x := by
  apply scale_back_physical_part (μ.restrict B) (fun x z => q z.1 = q x)
  intro η hη hac
  have hmem : ∀ᵐ x ∂η, x ∈ B := hac.ae_le (ae_restrict_mem hB)
  have hNo : ∀ᵐ x ∂η, x ∉ oneConditionalAtomTest μ q := hmem.mono ha
  have hm : η ≪ μ := hac.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  obtain ⟨S,U,hS,hU,hLaw,hKeep⟩ := preserving_observation_split_of_diffuse η q hq
    (diffuse_observation_after_discarding_conditional_atoms μ η q hq hm hNo)
  exact ⟨(fun x => (S x,U x)),hS.prodMk hU,hLaw,hKeep⟩

theorem any_piece_split_of_atomless
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ] (B : Set X) :
    ∃ F : X → X × ℝ, Measurable F ∧
      (μ.restrict B).map F = (μ.restrict B).prod ConditionalRead.uniformReal := by
  have h : ∃ F : X → X × ℝ, Measurable F ∧
      (μ.restrict B).map F = (μ.restrict B).prod ConditionalRead.uniformReal ∧
      ∀ᵐ _x ∂μ.restrict B, True := by
    apply scale_back_physical_part (μ.restrict B) (fun _ _ => True)
    intro η hη hac
    have hM : η ≪ μ := hac.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    let _ : NullSingletonClass η := ⟨fun x => hM (measure_singleton x)⟩
    obtain ⟨W,hW,hWη⟩ := ConditionalRead.exists_uniform_read η
    obtain ⟨F,hF,hFη⟩ := ConditionalRead.exists_uniform_sample (η.prod ConditionalRead.uniformReal)
    refine ⟨F ∘ W,hF.comp hW,?_,by simp⟩
    rw [← Measure.map_map hF hW,hWη,hFη]
  obtain ⟨F,hF,hLaw,_⟩ := h
  exact ⟨F,hF,hLaw⟩

end PhysicalPartReplay
#print axioms piece_preserving_failed_atom_test

section ExactThinFloor
open InvariantsUniversality.Transport.SharpRepair

set_option maxHeartbeats 1800000 in
theorem computedThinCarrier_actual_attainment
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (q : ℕ → X → ℝ) (hq : ∀ n, Measurable (q n)) :
    ∃ S : X → X, ∃ U : X → ℝ, Measurable S ∧ Measurable U ∧
      μ.map (fun x => (S x,U x)) = μ.prod ConditionalRead.uniformReal ∧
      μ {x | ¬ observedEventuallyEqual q x (S x)} = μ (computedThinCarrier μ q) := by
  classical
  let D := computedThinCarrier μ q
  have hD := (computedThinCarrier_maximal μ q hq).1
  let B : ℕ → Set X
  | 0 => D
  | n+1 => (oneConditionalAtomTest μ (q n))ᶜ
  have hB : ∀ n, MeasurableSet (B n)
  | 0 => hD
  | n+1 => (measurableSet_oneConditionalAtomTest μ (q n) (hq n)).compl
  have hE (x : X) : ∃ n, x ∈ B n := by
    by_cases hx : x ∈ D
    · exact ⟨0,hx⟩
    · have he : ∃ n, x ∉ oneConditionalAtomTest μ (q n) := by
        simpa only [D,computedThinCarrier,Set.mem_iInter,not_forall] using hx
      obtain ⟨n,hn⟩ := he
      exact ⟨n+1,hn⟩
  let j := firstDomain B hE
  have hj : Measurable j := measurable_first_domain B hB hE
  let P (n : ℕ) : Set X := j ⁻¹' {n}
  have hP (n : ℕ) : MeasurableSet (P n) := hj (measurableSet_singleton n)
  have hPB (n : ℕ) : P n ⊆ B n := by
    intro x hx
    have hx' : j x = n := hx
    have hh := firstDomain_mem B hE x
    change x ∈ B (j x) at hh
    rwa [hx'] at hh
  have hAll (n : ℕ) : ∃ F : X → X × ℝ, Measurable F ∧
      (μ.restrict (P n)).map F = (μ.restrict (P n)).prod ConditionalRead.uniformReal ∧
      ∀ᵐ x ∂μ.restrict (P n), x ∉ D → observedEventuallyEqual q x (F x).1 := by
    cases n with
    | zero =>
      obtain ⟨F,hF,hl⟩ := any_piece_split_of_atomless μ (P 0)
      refine ⟨F,hF,hl,(ae_restrict_mem (hP 0)).mono fun x hx h => ?_⟩
      exact (h (hPB 0 hx)).elim
    | succ n =>
      obtain ⟨F,hF,hl,hqkeep⟩ := piece_preserving_failed_atom_test μ (q n) (hq n)
        (P (n+1)) (hP (n+1)) (hPB (n+1))
      exact ⟨F,hF,hl,hqkeep.mono fun x hx _ => ⟨n,hx.symm⟩⟩
  choose F hF hLaw hKeep using hAll
  let G (x : X) := F (j x) x
  have hG : Measurable G := measurable_countable_branch j hj F hF
  have hRead (n : ℕ) : G =ᵐ[μ.restrict (P n)] F n := by
    filter_upwards [ae_restrict_mem (hP n)] with x hx
    have hx' : j x = n := hx
    change F (j x) x = F n x
    rw [hx']
  have hDisj : Pairwise (Disjoint on P) := by
    intro n m hn
    exact Disjoint.preimage j (Set.disjoint_singleton.mpr hn)
  have hUnion : ⋃ n, P n = univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨j x,rfl⟩
  have hSum : μ = Measure.sum (fun n => μ.restrict (P n)) := by
    have he := Measure.restrict_iUnion hDisj hP (μ:=μ)
    rwa [hUnion,Measure.restrict_univ] at he
  have hGsum : μ.map G = μ.prod ConditionalRead.uniformReal := by
    calc
      _ = (Measure.sum (fun n => μ.restrict (P n))).map G := congrArg (Measure.map G) hSum
      _ = Measure.sum (fun n => (μ.restrict (P n)).map G) := Measure.map_sum hG.aemeasurable
      _ = Measure.sum (fun n => (μ.restrict (P n)).prod ConditionalRead.uniformReal) := by
        congr 1
        funext n
        rw [Measure.map_congr (hRead n),hLaw n]
      _ = (Measure.sum (fun n => μ.restrict (P n))).prod ConditionalRead.uniformReal := by
        rw [Measure.prod_sum_left]
      _ = μ.prod ConditionalRead.uniformReal := congrArg (fun v => v.prod ConditionalRead.uniformReal) hSum.symm
  let S (x : X) := (G x).1
  let U (x : X) := (G x).2
  have hS : Measurable S := measurable_fst.comp hG
  have hU : Measurable U := measurable_snd.comp hG
  have hPair : μ.map (fun x => (S x,U x)) = μ.prod ConditionalRead.uniformReal := hGsum
  refine ⟨S,U,hS,hU,hPair,le_antisymm ?_ (computedThinCarrier_lower μ q hq S U hS hU hPair)⟩
  have he : ∀ᵐ x ∂μ, x ∉ D → observedEventuallyEqual q x (S x) := by
    rw [hSum]
    apply Measure.ae_sum_iff.mpr
    intro n
    filter_upwards [hKeep n,hRead n] with x hg hr hc
    change observedEventuallyEqual q x (G x).1
    rw [hr]
    exact hg hc
  apply measure_mono_ae
  filter_upwards [he] with x hx hn
  exact Classical.byContradiction (fun h => hn (hx h))

end ExactThinFloor
#print axioms computedThinCarrier_actual_attainment


section ExactComputedObstruction
variable {U : Type*} [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]

def actualFailureScores (μ : Measure X) (q : ℕ → X → ℝ) (m : Measure U) : Set ℝ≥0∞ :=
  {v | ∃ (S : X → X) (s : X → U), Measurable S ∧ Measurable s ∧
    μ.map (fun x => (S x,s x)) = μ.prod m ∧ μ {x | ¬ observedEventuallyEqual q x (S x)} = v}

def actualThinMasses (μ : Measure X) (q : ℕ → X → ℝ) : Set ℝ≥0∞ :=
  {v | ∃ B : Set X, MeasurableSet B ∧
    (∀ x, (B ∩ {y | observedEventuallyEqual q y x}).Countable) ∧ μ B = v}

set_option maxHeartbeats 1200000 in
theorem exact_computed_obstruction_for_atomless_spare
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (q : ℕ → X → ℝ) (hq : ∀ n, Measurable (q n))
    (m : Measure U) [IsProbabilityMeasure m] [NullSingletonClass m] :
    let v := μ (computedThinCarrier μ q)
    IsLeast (actualFailureScores μ q m) v ∧ IsGreatest (actualThinMasses μ q) v := by
  intro v
  obtain ⟨S,W,hS,hW,hPair,hFailure⟩ := computedThinCarrier_actual_attainment μ q hq
  obtain ⟨decode,hDecode,hDecoded⟩ := ConditionalRead.exists_uniform_sample m
  obtain ⟨encode,hEncode,hEncoded⟩ := ConditionalRead.exists_uniform_read m
  have hLaw : μ.map (fun x => (S x,decode (W x))) = μ.prod m := by
    change μ.map (Prod.map id decode ∘ fun x => (S x,W x)) = _
    rw [← Measure.map_map (measurable_id.prodMap hDecode) (hS.prodMk hW),hPair,
      ← Measure.map_prod_map _ _ measurable_id hDecode,hDecoded,Measure.map_id]
  have hD := computedThinCarrier_maximal μ q hq
  refine ⟨⟨⟨S,decode ∘ W,hS,hDecode.comp hW,hLaw,hFailure⟩,?_⟩,
      ⟨⟨computedThinCarrier μ q,hD.1,hD.2.1,rfl⟩,?_⟩⟩
  · rintro a ⟨S',W',hS',hW',hPair',hF⟩
    have hCode : μ.map (fun x => (S' x,encode (W' x))) = μ.prod ConditionalRead.uniformReal := by
      change μ.map (Prod.map id encode ∘ fun x => (S' x,W' x)) = _
      rw [← Measure.map_map (measurable_id.prodMap hEncode) (hS'.prodMk hW'),hPair',
        ← Measure.map_prod_map _ _ measurable_id hEncode,hEncoded,Measure.map_id]
    exact hF ▸ computedThinCarrier_lower μ q hq S' (encode ∘ W') hS' (hEncode.comp hW') hCode
  · rintro a ⟨B,hB,hThin,rfl⟩
    exact (hD.2.2 B hB hThin).2

theorem exact_computed_obstruction_fair_Cantor
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (q : ℕ → X → ℝ) (hq : ∀ n, Measurable (q n)) :
    let m := Measure.infinitePi (fun _ : ℕ => InvariantsUniversality.Transport.ProductMonge.fairDigit)
    let v := μ (computedThinCarrier μ q)
    IsLeast (actualFailureScores μ q m) v ∧ IsGreatest (actualThinMasses μ q) v := by
  intro m v
  let _ : NullSingletonClass m := InvariantsUniversality.Transport.ProductMonge.fair_bernoulli_null_singletons
  exact exact_computed_obstruction_for_atomless_spare μ q hq m

end ExactComputedObstruction
#print axioms exact_computed_obstruction_fair_Cantor


section ExactTargetScores
open InvariantsUniversality.Transport.ProductMonge

set_option maxHeartbeats 1000000 in
theorem replay_has_at_most_forward_failure
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure X)
    (R : Set (X × X)) (hR : MeasurableSet R)
    (hTrans : ∀ x y z, (x,y) ∈ R → (y,z) ∈ R → (x,z) ∈ R)
    {S : X → X} {U : X → ℝ} (hS : Measurable S) (hU : Measurable U)
    (hPair : μ.map (fun x => (S x,U x)) = μ.prod ConditionalRead.uniformReal)
    (Q : Measure (X × X)) (hQ₁ : Q.map Prod.fst = μ) (hQ₂ : Q.map Prod.snd = ν) :
    ∃ T : X → X, Measurable T ∧ μ.map T = ν ∧
      Q.real R ≤ μ.real {x | (x,T x) ∈ R} + μ.real {x | (x,S x) ∉ R} := by
  have hQFin : IsFiniteMeasure Q := by
    constructor
    have he := congrArg (fun ξ : Measure X => ξ univ) hQ₁
    change Q.map Prod.fst univ = μ univ at he
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at he
    exact he.trans_lt (measure_lt_top μ univ)
  obtain ⟨K,hK,hKlaw⟩ := ConditionalRead.exists_standardBorel_replay Q
  change ((Q.map Prod.fst).prod ConditionalRead.uniformReal).map (fun z => (z.1,K z)) = Q at hKlaw
  rw [hQ₁] at hKlaw
  let G (x : X) := (S x,U x)
  let H (z : X × ℝ) := (z.1,K z)
  let J := H ∘ G
  let T := K ∘ G
  have hG : Measurable G := hS.prodMk hU
  have hH : Measurable H := measurable_fst.prodMk hK
  have hJ : Measurable J := hH.comp hG
  have hT : Measurable T := hK.comp hG
  have hJlaw : μ.map J = Q := by
    change μ.map (H ∘ G) = Q
    rw [← Measure.map_map hH hG,hPair]
    exact hKlaw
  refine ⟨T,hT,?_,?_⟩
  · change μ.map (Prod.snd ∘ J) = ν
    rw [← Measure.map_map measurable_snd hJ,hJlaw,hQ₂]
  · let B : Set X := {x | (x,T x) ∈ R}
    let F : Set X := {x | (x,S x) ∉ R}
    have hs : J ⁻¹' R ⊆ B ∪ F := by
      intro x hx
      by_cases h : (x,S x) ∈ R
      · exact Or.inl (hTrans x (S x) (T x) h hx)
      · exact Or.inr h
    rw [← hJlaw,measureReal_def,Measure.map_apply hJ hR]
    calc
      _ ≤ (μ B + μ F).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
          ((measure_mono hs).trans (measure_union_le _ _))
      _ = _ := ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)

omit [StandardBorelSpace X] [Nonempty X] in
private theorem scoreUpperDet (μ ν : Measure X) [IsFiniteMeasure μ] (R : Set (X × X)) :
    BddAbove (deterministicTestScores μ ν R) := by
  refine ⟨μ.real univ,?_⟩
  rintro v ⟨T,_,_,rfl⟩
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))

omit [StandardBorelSpace X] [Nonempty X] in
private theorem scoreUpperRand (μ ν : Measure X) [IsProbabilityMeasure μ] (R : Set (X × X)) :
    BddAbove (randomizedTestScores μ ν R) := by
  refine ⟨1,?_⟩
  rintro v ⟨Q,hQ,_,rfl⟩
  have hm := congrArg (fun ξ : Measure X => ξ univ) hQ
  change Q.map Prod.fst univ = μ univ at hm
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,measure_univ (μ:=μ)] at hm
  exact (ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) ((measure_mono (subset_univ _)).trans_eq hm)).trans_eq (by simp)

private theorem scoreDetNonempty (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] (R : Set (X × X)) :
    (deterministicTestScores μ ν R).Nonempty := by
  obtain ⟨W,hW,hWl⟩ := ConditionalRead.exists_uniform_read μ
  obtain ⟨F,hF,hFl⟩ := ConditionalRead.exists_uniform_sample ν
  refine ⟨_,F ∘ W,hF.comp hW,?_,rfl⟩
  rw [← Measure.map_map hF hW,hWl,hFl]

omit [StandardBorelSpace X] [Nonempty X] in
private theorem scoreRandNonempty (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (R : Set (X × X)) : (randomizedTestScores μ ν R).Nonempty := by
  refine ⟨_,μ.prod ν,?_,?_,rfl⟩
  · rw [Measure.map_fst_prod,measure_univ,one_smul]
  · rw [Measure.map_snd_prod,measure_univ,one_smul]

theorem computed_gap_bounded_for_all_targets
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass μ]
    (q : ℕ → X → ℝ) (hq : ∀ n, Measurable (q n))
    (hTrans : ∀ x y z, observedEventuallyEqual q x y →
      observedEventuallyEqual q y z → observedEventuallyEqual q x z) :
    let R := {z : X × X | observedEventuallyEqual q z.1 z.2}
    sSup (randomizedTestScores μ ν R) - sSup (deterministicTestScores μ ν R) ≤
      μ.real (computedThinCarrier μ q) := by
  intro R
  obtain ⟨S,U,hS,hU,hPair,hFail⟩ := computedThinCarrier_actual_attainment μ q hq
  apply sub_le_iff_le_add.mpr
  apply csSup_le (scoreRandNonempty μ ν R)
  rintro a ⟨Q,hQx,hQy,rfl⟩
  obtain ⟨T,hT,hl,hScore⟩ := replay_has_at_most_forward_failure μ ν R
    (measurableSet_observedEventuallyEqual q hq) hTrans hS hU hPair Q hQx hQy
  have hh : μ.real {x | (x,T x) ∈ R} ≤ sSup (deterministicTestScores μ ν R) :=
    le_csSup (scoreUpperDet μ ν R) ⟨T,hT,hl,rfl⟩
  have he : μ.real {x | (x,S x) ∉ R} = μ.real (computedThinCarrier μ q) :=
    congrArg ENNReal.toReal hFail
  rw [he] at hScore
  rw [add_comm]
  exact hScore.trans (add_le_add_left hh _)

end ExactTargetScores
#print axioms computed_gap_bounded_for_all_targets


section ProtectedWorstTarget
open InvariantsUniversality.Transport.ProductMonge

set_option maxHeartbeats 1200000 in
theorem protected_target_exact_gap
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (q : ℕ → X → ℝ) (hq : ∀ n, Measurable (q n))
    (hTrans : ∀ x y z, observedEventuallyEqual q x y →
      observedEventuallyEqual q y z → observedEventuallyEqual q x z)
    (i : X × ℝ → X) (hi : Measurable i) (hinj : Injective i)
    (hProt : ∀ z, observedEventuallyEqual q z.1 (i z) ∧ observedEventuallyEqual q (i z) z.1) :
    let R := {z : X × X | observedEventuallyEqual q z.1 z.2}
    let u := ConditionalRead.uniformReal
    let target := (μ.prod u).map i
    sSup (randomizedTestScores μ target R) = 1 ∧
    sSup (randomizedTestScores μ target R) - sSup (deterministicTestScores μ target R) =
      μ.real (computedThinCarrier μ q) := by
  intro R u target
  let e := hi.measurableEmbedding hinj
  let F (z : X × ℝ) := (z.1,i z)
  let Q := (μ.prod u).map F
  have hF : Measurable F := measurable_fst.prodMk hi
  have hQ₁ : Q.map Prod.fst = μ := by
    rw [show Q = _ from rfl,Measure.map_map measurable_fst hF]
    change (μ.prod u).map Prod.fst = μ
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hQ₂ : Q.map Prod.snd = target := by rw [show Q = _ from rfl,Measure.map_map measurable_snd hF]; rfl
  have hR : MeasurableSet R := measurableSet_observedEventuallyEqual q hq
  have hQR : Q.real R = 1 := by
    rw [show Q = _ from rfl,measureReal_def,Measure.map_apply hF hR]
    have he : F ⁻¹' R = univ := Set.eq_univ_of_forall (fun z => (hProt z).1)
    rw [he,measure_univ]
    norm_num
  have hSupQ' : sSup (randomizedTestScores μ target R) ≤ 1 := by
    have hNon : (randomizedTestScores μ target R).Nonempty := ⟨1,Q,hQ₁,hQ₂,hQR⟩
    apply csSup_le hNon
    rintro a ⟨P,hP,_,rfl⟩
    have hm := congrArg (fun ξ : Measure X => ξ univ) hP
    change P.map Prod.fst univ = μ univ at hm
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,measure_univ (μ:=μ)] at hm
    exact (ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) ((measure_mono (subset_univ _)).trans_eq hm)).trans_eq (by simp)
  have hSupQfinal : sSup (randomizedTestScores μ target R) = 1 :=
    le_antisymm hSupQ' (le_csSup (scoreUpperRand μ target R) ⟨Q,hQ₁,hQ₂,hQR⟩)
  refine ⟨hSupQfinal,le_antisymm ?_ ?_⟩
  · let _ : IsProbabilityMeasure target := by unfold target; infer_instance
    exact computed_gap_bounded_for_all_targets μ target q hq hTrans
  · rw [hSupQfinal]
    apply le_sub_comm.mp
    let _ : IsProbabilityMeasure target := by unfold target; infer_instance
    apply csSup_le (scoreDetNonempty μ target R)
    rintro a ⟨T,hT,hTlaw,rfl⟩
    let J := e.invFun ∘ T
    let S (x : X) := (J x).1
    let U (x : X) := (J x).2
    have hJ : Measurable J := e.measurable_invFun.comp hT
    have hS : Measurable S := measurable_fst.comp hJ
    have hU : Measurable U := measurable_snd.comp hJ
    have hinv : e.invFun ∘ i = id := funext e.leftInverse_invFun
    have hPair : μ.map (fun x => (S x,U x)) = μ.prod u := by
      change μ.map J = _
      rw [show J = _ from rfl,← Measure.map_map e.measurable_invFun hT,hTlaw,
        show target = _ from rfl,Measure.map_map e.measurable_invFun hi,hinv,Measure.map_id]
    have hRange : ∀ᵐ y ∂target, y ∈ range i :=
      ae_map_mem_range e.measurableSet_range hi.aemeasurable
    have hre : ∀ᵐ x ∂μ, i (J x) = T x := by
      have he : ∀ᵐ y ∂μ.map T, y ∈ range i := by rwa [hTlaw]
      filter_upwards [ae_of_ae_map hT.aemeasurable he] with x hx
      obtain ⟨z,hz⟩ := hx
      change i (e.invFun (T x)) = T x
      rw [← hz,e.leftInverse_invFun]
    let B := {x | (x,T x) ∈ R}
    let C := {x | observedEventuallyEqual q x (S x)}
    have hEq : B =ᵐ[μ] C := by
      filter_upwards [hre] with x hx
      change observedEventuallyEqual q x (T x) = observedEventuallyEqual q x (S x)
      rw [← hx]
      exact propext ⟨fun h => hTrans _ _ _ h (hProt (J x)).2,fun h => hTrans _ _ _ h (hProt (J x)).1⟩
    have hC : MeasurableSet C := (measurable_id.prodMk hS) hR
    have he' : μ.real B = μ.real C := congrArg ENNReal.toReal (measure_congr hEq)
    have hCut : μ.real C + μ.real Cᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hC,measureReal_def,measure_univ,ENNReal.toReal_one]
    have hLower : μ.real (computedThinCarrier μ q) ≤ μ.real Cᶜ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (computedThinCarrier_lower μ q hq S U hS hU hPair)
    change μ.real B ≤ _
    linarith
end ProtectedWorstTarget
#print axioms protected_target_exact_gap

section EventualEqualityTargets
open InvariantsUniversality.Transport.ProductMonge
open InvariantsUniversality.Transport.SharpRepair

omit [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] in
private theorem observedEventuallyEqual_symm (q : ℕ → X → ℝ) {x y : X} :
    observedEventuallyEqual q x y → observedEventuallyEqual q y x := by
  rintro ⟨n,h⟩
  exact ⟨n,h.symm⟩

omit [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] in
theorem observedEventuallyEqual_trans_of_increasing (q : ℕ → X → ℝ)
    (hInc : ∀ n m, n ≤ m → ∀ x y, q n x = q n y → q m x = q m y)
    {x y z : X} (hxy : observedEventuallyEqual q x y) (hyz : observedEventuallyEqual q y z) :
    observedEventuallyEqual q x z := by
  obtain ⟨n,hn⟩ := hxy
  obtain ⟨m,hm⟩ := hyz
  exact ⟨max n m,(hInc n _ (le_max_left _ _) x y hn).trans (hInc m _ (le_max_right _ _) y z hm)⟩

omit [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] in
theorem observedEventuallyEqual_depth_zero (q : ℕ → X → ℝ)
    (hInc : ∀ n m, n ≤ m → ∀ x y, q n x = q n y → q m x = q m y) :
    physicalRepairDepth {z : X × X | observedEventuallyEqual q z.1 z.2} = 0 := by
  apply le_antisymm _ zero_le
  apply (physicalRepairDepth_le_iff _ _).2
  intro p hAlt hFree
  match p with
  | [] => simp
  | [u] => simp
  | u :: v :: rest =>
    have hu := hAlt.2.1 u (by simp)
    have hv := hAlt.2.1 v (by simp)
    have hb := hAlt.2.2 (v.1,u.2) (by simp [pathBackward])
    have h := observedEventuallyEqual_trans_of_increasing q hInc hu
      (observedEventuallyEqual_trans_of_increasing q hInc (observedEventuallyEqual_symm q hb) hv)
    exact (hFree [] u [] v rest rfl h).elim

variable [TopologicalSpace X] [BorelSpace X] [PolishSpace X]

set_option maxHeartbeats 1700000 in
theorem protected_observed_eventual_equivalence_exact_target_theorem
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (q : ℕ → X → ℝ) (hq : ∀ n, Measurable (q n))
    (hInc : ∀ n m, n ≤ m → ∀ x y, q n x = q n y → q m x = q m y)
    (i : X × ℝ → X) (hi : Measurable i) (hinj : Injective i)
    (hProt : ∀ z, observedEventuallyEqual q z.1 (i z) ∧ observedEventuallyEqual q (i z) z.1) :
    let R := {z : X × X | observedEventuallyEqual q z.1 z.2}
    let v := μ.real (computedThinCarrier μ q)
    IsGreatest (range (fun ν : ProbabilityMeasure X =>
      sSup (randomizedTestScores μ (ν : Measure X) R) -
        sSup (deterministicTestScores μ (ν : Measure X) R))) v ∧
    (v = 0 ↔ ∀ ν : ProbabilityMeasure X, ∃ T : X → X,
      Measurable T ∧ μ.map T = (ν : Measure X) ∧
      ∀ (Q : Measure (X × X)) [IsProbabilityMeasure Q],
        Q.fst = μ → Q.snd = (ν : Measure X) → Q.real R ≤ μ.real {x | (x,T x) ∈ R}) := by
  intro R v
  have hTrans : ∀ x y z, (x,y) ∈ R → (y,z) ∈ R → (x,z) ∈ R :=
    fun _ _ _ => observedEventuallyEqual_trans_of_increasing q hInc
  have hR : MeasurableSet R := measurableSet_observedEventuallyEqual q hq
  let target := (μ.prod ConditionalRead.uniformReal).map i
  let _ : IsProbabilityMeasure target := by unfold target; infer_instance
  let ν₀ : ProbabilityMeasure X := ⟨target,inferInstance⟩
  have hν := protected_target_exact_gap μ q hq hTrans i hi hinj hProt
  refine ⟨⟨⟨ν₀,hν.2⟩,?_⟩,⟨?_,?_⟩⟩
  · rintro a ⟨ν, rfl⟩
    exact computed_gap_bounded_for_all_targets μ (ν : Measure X) q hq hTrans
  · intro hz ν
    have hf : physicalRepairDepth R ≠ ⊤ := by
      rw [observedEventuallyEqual_depth_zero q hInc]
      simp
    obtain ⟨Q,hQF,hQx,hQy,hQmax⟩ := finite_depth_borel_test_has_best_coupling μ
      (ν : Measure X) R hR hR.analyticSet hf
    let _ := hQF
    obtain ⟨S,U,hS,hU,hPair,hFail⟩ := computedThinCarrier_actual_attainment μ q hq
    have h0 : μ (computedThinCarrier μ q) = 0 := by
      change (μ (computedThinCarrier μ q)).toReal = 0 at hz
      exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
    have hSgood : ∀ᵐ x ∂μ, (x,S x) ∈ R := ae_iff.mpr (hFail.trans h0)
    obtain ⟨T,hT,hTlaw,hScore⟩ := replay_dominates_score_from_forward_pair μ (ν : Measure X)
      R hR (fun x y => (x,y) ∈ R) hTrans hS hU hPair hSgood Q hQx hQy
    refine ⟨T,hT,hTlaw,?_⟩
    intro P hP hPx hPy
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (hQmax P hPx hPy)).trans hScore
  · intro h
    obtain ⟨T,hT,hTlaw,hMax⟩ := h ν₀
    have hB : sSup (randomizedTestScores μ target R) ≤ μ.real {x | (x,T x) ∈ R} := by
      apply csSup_le (scoreRandNonempty μ target R)
      rintro a ⟨P,hP₁,hP₂,rfl⟩
      have hm := congrArg (fun ξ : Measure X => ξ univ) hP₁
      change P.map Prod.fst univ = μ univ at hm
      rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,measure_univ (μ:=μ)] at hm
      let _ : IsProbabilityMeasure P := ⟨hm⟩
      exact hMax P hP₁ hP₂
    have hLower : 1 ≤ sSup (deterministicTestScores μ target R) :=
      hν.1 ▸ hB.trans (le_csSup (scoreUpperDet μ target R) ⟨T,hT,hTlaw,rfl⟩)
    have hv : 0 ≤ v := ENNReal.toReal_nonneg
    apply le_antisymm _ hv
    change μ.real (computedThinCarrier μ q) ≤ 0
    rw [← hν.2,hν.1]
    exact sub_nonpos.mpr hLower

end EventualEqualityTargets
#print axioms protected_observed_eventual_equivalence_exact_target_theorem

section UncountableStandardBorelAlphabet
open InvariantsUniversality.Transport.ProductMonge Filter

variable {A : Type*} [MeasurableSpace A] [TopologicalSpace A] [BorelSpace A] [PolishSpace A]

private noncomputable def tailObservation (n : ℕ) (x : ℕ → A) : ℝ :=
  embeddingReal (ℕ → A) (fun k => x (n+k))

private theorem tailObservation_measurable (n : ℕ) :
    Measurable (tailObservation (A:=A) n) :=
  (measurableEmbedding_embeddingReal (ℕ → A)).measurable.comp
    (Measurable.of_eval (fun i => measurable_pi_apply (n+i)))

private theorem tailObservation_eq_iff (n : ℕ) (x y : ℕ → A) :
    tailObservation n x = tailObservation n y ↔ ∀ k, n ≤ k → x k = y k := by
  have hi := (measurableEmbedding_embeddingReal (ℕ → A)).injective
  constructor
  · intro h k hk
    have he : (fun j => x (n+j)) = fun j => y (n+j) := hi h
    have hm := congrFun he (k-n)
    have hj : n + (k-n) = k := by omega
    simpa only [hj] using hm
  · intro h
    have he : (fun j => x (n+j)) = fun j => y (n+j) :=
      funext fun j => h _ (Nat.le_add_right n j)
    exact congrArg (embeddingReal (ℕ → A)) he

private theorem tailObservation_equivalence (x y : ℕ → A) :
    observedEventuallyEqual tailObservation x y ↔ ∀ᶠ k in atTop, x k = y k := by
  rw [eventually_atTop]
  exact ⟨fun ⟨n,h⟩ => ⟨n,(tailObservation_eq_iff n x y).mp h⟩,
    fun ⟨n,h⟩ => ⟨n,(tailObservation_eq_iff n x y).mpr h⟩⟩

private noncomputable def protectedTailInsert (e : (A × ℝ) ≃ᵐ A) (z : (ℕ → A) × ℝ) : ℕ → A
  | 0 => e (z.1 0,z.2)
  | n+1 => z.1 (n+1)

omit [TopologicalSpace A] [BorelSpace A] [PolishSpace A] in
private theorem protectedTailInsert_measurable (e : (A × ℝ) ≃ᵐ A) :
    Measurable (protectedTailInsert e) := by
  apply Measurable.of_eval
  intro n
  cases n with
  | zero =>
    exact e.measurable.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)
  | succ n => exact (measurable_pi_apply (n+1)).comp measurable_fst

omit [TopologicalSpace A] [BorelSpace A] [PolishSpace A] in
private theorem protectedTailInsert_injective (e : (A × ℝ) ≃ᵐ A) :
    Injective (protectedTailInsert e) := by
  intro z z' h
  have hz : (z.1 0,z.2) = (z'.1 0,z'.2) := e.injective (congrFun h 0)
  refine Prod.ext ?_ (congrArg (Prod.snd : A × ℝ → ℝ) hz)
  funext n
  cases n with
  | zero => exact congrArg Prod.fst hz
  | succ n => exact congrFun h (n+1)

set_option maxHeartbeats 1800000 in
theorem eventual_equality_worst_shortfall_exact
    (hA : ¬Countable A) (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    let R := {z : (ℕ → A) × (ℕ → A) | ∀ᶠ k in atTop, z.1 k = z.2 k}
    ∃ B : Set (ℕ → A), MeasurableSet B ∧
      (∀ x, (B ∩ {y | (y,x) ∈ R}).Countable) ∧
      (∀ D : Set (ℕ → A), MeasurableSet D → (∀ x, (D ∩ {y | (y,x) ∈ R}).Countable) → μ D ≤ μ B) ∧
      IsGreatest (range (fun ν : ProbabilityMeasure (ℕ → A) =>
        sSup (randomizedTestScores μ (ν : Measure (ℕ → A)) R) -
          sSup (deterministicTestScores μ (ν : Measure (ℕ → A)) R))) (μ.real B) ∧
      (μ.real B = 0 ↔ ∀ ν : ProbabilityMeasure (ℕ → A), ∃ T : (ℕ → A) → (ℕ → A),
        Measurable T ∧ μ.map T = (ν : Measure (ℕ → A)) ∧
        ∀ (Q : Measure ((ℕ → A) × (ℕ → A))) [IsProbabilityMeasure Q],
          Q.fst = μ → Q.snd = (ν : Measure (ℕ → A)) → Q.real R ≤ μ.real {x | (x,T x) ∈ R}) := by
  intro R
  let _ : Nonempty (ℕ → A) := nonempty_of_isProbabilityMeasure μ
  have hXY : ¬ Countable (A × ℝ) := by
    intro hc
    let _ := hc
    exact hA (Function.Injective.countable (f:=fun a : A => (a,(0 : ℝ)))
      (fun x y h => congrArg Prod.fst h))
  let e : (A × ℝ) ≃ᵐ A := PolishSpace.measurableEquivOfNotCountable hXY hA
  let i := protectedTailInsert e
  have hProt (z : (ℕ → A) × ℝ) :
      observedEventuallyEqual tailObservation z.1 (i z) ∧ observedEventuallyEqual tailObservation (i z) z.1 := by
    have hh : ∀ᶠ n : ℕ in atTop, z.1 n = i z n := (eventually_gt_atTop (0 : ℕ)).mono
      (fun n hn => by cases n with | zero => exact (Nat.lt_irrefl _ hn).elim | succ n => rfl)
    exact ⟨(tailObservation_equivalence _ _).mpr hh,
      (tailObservation_equivalence _ _).mpr (hh.mono fun _ h => h.symm)⟩
  have hInc (n m : ℕ) (hn : n ≤ m) (x y : ℕ → A)
      (h : tailObservation n x = tailObservation n y) : tailObservation m x = tailObservation m y :=
    (tailObservation_eq_iff m x y).mpr fun k hk =>
      (tailObservation_eq_iff n x y).mp h k (hn.trans hk)
  have he : {z : (ℕ → A) × (ℕ → A) | observedEventuallyEqual tailObservation z.1 z.2} = R := by
    ext z
    exact tailObservation_equivalence z.1 z.2
  have h := protected_observed_eventual_equivalence_exact_target_theorem μ tailObservation
    tailObservation_measurable hInc i (protectedTailInsert_measurable e) (protectedTailInsert_injective e) hProt
  simp only [he] at h
  refine ⟨computedThinCarrier μ tailObservation,?_,?_,?_,h.1,h.2⟩
  · exact (computedThinCarrier_maximal μ tailObservation tailObservation_measurable).1
  · intro x
    have hD := (computedThinCarrier_maximal μ tailObservation tailObservation_measurable).2.1 x
    have hxy : {y : ℕ → A | observedEventuallyEqual tailObservation y x} = {y | (y,x) ∈ R} := by
      ext y
      exact tailObservation_equivalence y x
    rwa [hxy] at hD
  · intro D hD hd
    have hh (x : ℕ → A) : (D ∩ {y | observedEventuallyEqual tailObservation y x}).Countable := by
      have hxy : {y : ℕ → A | observedEventuallyEqual tailObservation y x} = {y | (y,x) ∈ R} := by
        ext y
        exact tailObservation_equivalence y x
      rw [hxy]
      exact hd x
    exact ((computedThinCarrier_maximal μ tailObservation tailObservation_measurable).2.2 D hD hh).2

end UncountableStandardBorelAlphabet
#print axioms eventual_equality_worst_shortfall_exact


section LiteralSmoothPresentation

theorem computed_obstruction_for_smooth_presentations
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (E : ℕ → X → X → Prop)
    (hSmooth : ∀ n, ∃ q : X → ℝ, Measurable q ∧ ∀ x y, E n x y ↔ q x = q y) :
    let R := fun x y => ∃ n, E n x y
    let m := Measure.infinitePi (fun _ : ℕ => InvariantsUniversality.Transport.ProductMonge.fairDigit)
    ∃ v : ℝ≥0∞,
      IsLeast {t : ℝ≥0∞ | ∃ (S : X → X) (U : X → ℕ → Bool), Measurable S ∧ Measurable U ∧
        μ.map (fun x => (S x,U x)) = μ.prod m ∧ μ {x | ¬ R x (S x)} = t} v ∧
      IsGreatest {t : ℝ≥0∞ | ∃ B : Set X, MeasurableSet B ∧
        (∀ x, (B ∩ {y | R y x}).Countable) ∧ μ B = t} v := by
  intro R m
  choose q hq hC using hSmooth
  have hEq : observedEventuallyEqual q = R := by
    funext x y
    exact propext ⟨fun ⟨n,h⟩ => ⟨n,(hC n x y).2 h⟩,fun ⟨n,h⟩ => ⟨n,(hC n x y).1 h⟩⟩
  have h := exact_computed_obstruction_fair_Cantor μ q hq
  refine ⟨μ (computedThinCarrier μ q),?_⟩
  simpa only [actualFailureScores,actualThinMasses,hEq] using h

end LiteralSmoothPresentation
#print axioms computed_obstruction_for_smooth_presentations

end InvariantsUniversality.Transport.ComputedObstruction
