module
public import DisjointObservations
import all DisjointObservations
import all MeasureSigmaJoin
import all MeasureGeometry
public section
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function Topology TopologicalSpace
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology symmDiff
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

variable {Ω : Type*}
local instance ordinaryStoneBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) := borel _
local instance ordinaryStoneBorelSpace (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩

/-- Least actual Boolean algebra containing both raw families. This is
the ordinary join on the given set, not the corresponding sigma-join. -/
structure IsActualOrdinaryJoin (M N R : ConcreteSetAlgebra Ω) : Prop where
  left_le : M.events⊆R.events
  right_le : N.events⊆R.events
  least : ∀ A : ConcreteSetAlgebra Ω, M.events⊆A.events → N.events⊆A.events → R.events⊆A.events

variable {M N R : ConcreteSetAlgebra Ω}

def ordinaryOutputAlgebra (hN : N.events⊆R.events) : ConcreteSetAlgebra (RawStoneSpace R) := {
  events := range (fun u : N.Event => rawStoneHat R ⟨u.1,hN u.2⟩)
  empty_mem := ⟨⟨∅,N.empty_mem⟩,rawStoneHat_empty R⟩
  compl_mem := by
    rintro U ⟨u,rfl⟩
    exact ⟨⟨u.1ᶜ,N.compl_mem u.2⟩,rawStoneHat_compl R ⟨u.1,hN u.2⟩⟩
  union_mem := by
    rintro U V ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨⟨u.1∪v.1,N.union_mem u.2 v.2⟩,rawStoneHat_union R ⟨u.1,hN u.2⟩ ⟨v.1,hN v.2⟩⟩ }

theorem ordinaryOutputAlgebra_measurable (hN : N.events⊆R.events) :
    ∀ C∈(ordinaryOutputAlgebra hN).events, MeasurableSet C := by
  rintro C ⟨u,rfl⟩
  exact (rawStoneHat_isClopen R _).isClosed.measurableSet

theorem ordinaryOutputAlgebra_event_preimage (hN : N.events⊆R.events) (u : N.Event) :
    (rawStoneRestrict N hN) ⁻¹' rawStoneHat N u=rawStoneHat R ⟨u.1,hN u.2⟩ :=
  rawStoneRestrict_hat N hN u

theorem ordinaryJoin_all_clopen_in_generated (h : IsActualOrdinaryJoin M N R) :
    ∀ C : Set (RawStoneSpace R), IsClopen C →
      MeasurableSet[MeasurableSpace.generateFrom
        (observationGenerators (rawStoneRestrict M h.left_le) (ordinaryOutputAlgebra h.right_le).events)] C := by
  classical
  let m := MeasurableSpace.generateFrom
    (observationGenerators (rawStoneRestrict M h.left_le) (ordinaryOutputAlgebra h.right_le).events)
  let A : ConcreteSetAlgebra Ω := {
    events := {C | ∃ hC : C∈R.events, MeasurableSet[m] (rawStoneHat R ⟨C,hC⟩)}
    empty_mem := ⟨R.empty_mem,by rw [rawStoneHat_empty]; exact @MeasurableSet.empty _ m⟩
    compl_mem := by
      rintro C ⟨hC,hCm⟩
      exact ⟨R.compl_mem hC,by rw [rawStoneHat_compl R ⟨C,hC⟩]; exact hCm.compl⟩
    union_mem := by
      rintro C D ⟨hC,hCm⟩ ⟨hD,hDm⟩
      exact ⟨R.union_mem hC hD,by rw [rawStoneHat_union R ⟨C,hC⟩ ⟨D,hD⟩]; exact hCm.union hDm⟩ }
  have hM : M.events⊆A.events := by
    intro U hU
    refine ⟨h.left_le hU,?_⟩
    rw [← rawStoneRestrict_hat M h.left_le ⟨U,hU⟩]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr
      ⟨rawStoneHat M ⟨U,hU⟩,(rawStoneHat_isClopen M _).isClosed.measurableSet,rfl⟩)
  have hN : N.events⊆A.events := by
    intro U hU
    exact ⟨h.right_le hU,MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨⟨U,hU⟩,rfl⟩)⟩
  intro C hC
  obtain ⟨u,rfl⟩ := rawStoneHat_surj_clopen R hC
  obtain ⟨_,hu⟩ := h.least A hM hN u.2
  exact hu

theorem ordinaryJoin_generated_density (h : IsActualOrdinaryJoin M N R)
    (ν : Measure (RawStoneSpace R)) [IsFiniteMeasure ν] [ν.Regular] :
    ∀ C, MeasurableSet C → ∀ ε : ℝ≥0∞, 0<ε →
      ∃ Q, MeasurableSet[MeasurableSpace.generateFrom
        (observationGenerators (rawStoneRestrict M h.left_le) (ordinaryOutputAlgebra h.right_le).events)] Q ∧
        ν (Q∆C)<ε := by
  intro C hC ε hε
  have hε' : ε/2≠0 := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨K,hKC,hK,hKε⟩ := hC.exists_isCompact_sdiff_lt (measure_ne_top ν C) hε'
  obtain ⟨U,hCU,hU,_,hUε⟩ := hC.exists_isOpen_sdiff_lt (measure_ne_top ν C) hε'
  have hKU : K⊆U := hKC.trans hCU
  classical
  choose V hV hVK hVU using fun x : K =>
    (rawStoneHat_basis R).exists_subset_of_mem_open (hKU x.2) hU
  have hVo (x : K) : IsOpen (V x) := by
    obtain ⟨a,ha⟩ := hV x
    rw [← ha]
    exact (rawStoneHat_isClopen R _).isOpen
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover V hVo
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hVK ⟨x,hx⟩⟩)
  let Q := ⋃ x ∈ F,V x
  have hCl : IsClopen Q := by
    apply F.finite_toSet.isClopen_biUnion
    intro x _
    obtain ⟨a,ha⟩ := hV x
    rw [← ha]
    exact rawStoneHat_isClopen R _
  have hQU : Q⊆U := iUnion₂_subset (fun x _ => hVU x)
  refine ⟨Q,ordinaryJoin_all_clopen_in_generated h Q hCl,?_⟩
  have hsd : Q∆C⊆(U\C)∪(C\K) :=
    union_subset ((sdiff_subset_sdiff_left hQU).trans subset_union_left)
      ((sdiff_subset_sdiff_right hF).trans subset_union_right)
  exact (measure_mono hsd).trans_lt ((measure_union_le _ _).trans_lt
    ((ENNReal.add_lt_add hUε hKε).trans_eq (ENNReal.add_halves ε)))

#print axioms ordinaryJoin_all_clopen_in_generated
#print axioms ordinaryJoin_generated_density
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function Topology TopologicalSpace
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology symmDiff
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

variable {Ω : Type*}
local instance ordinaryRetractBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) := borel _
local instance ordinaryRetractBorelSpace (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩
variable (R : ConcreteSetAlgebra Ω)
local notation "S" => RawStoneSpace R
local notation "B" => (measurableConcreteSetAlgebra S)

def ordinaryHatInBorel (u : R.Event) : (ConcreteSetAlgebra.Event B) :=
  ⟨rawStoneHat R u,(rawStoneHat_isClopen R u).isClosed.measurableSet⟩

@[expose] def ordinaryBorelStoneCoord (w : (ConcreteSetAlgebra.Event B)→Bool) (u : R.Event) : Bool :=
  w (ordinaryHatInBorel R u)

theorem ordinaryBorelStoneCoord_continuous :
    Continuous (ordinaryBorelStoneCoord R) :=
  continuous_pi (fun u => continuous_apply (ordinaryHatInBorel R u))

theorem ordinaryBorelStoneCoord_eval (x : S) :
    ordinaryBorelStoneCoord R (rawStoneEval B x)=x.1 := by
  classical
  funext u
  change (if x∈rawStoneHat R u then true else false)=x.1 u
  cases h : x.1 u <;> simp [rawStoneHat,h]

/-- Return from the Stone space of the full Borel field to the original
compact Stone space, using only continuous clopen coordinates. -/
@[expose] def ordinaryBorelStoneReturn : C(RawStoneSpace B,S) := by
  have hClosed : IsClosed ((ordinaryBorelStoneCoord R) ⁻¹'
      (closure (range (rawStoneEval R)))) := isClosed_closure.preimage (ordinaryBorelStoneCoord_continuous R)
  have hSub : range (rawStoneEval B)⊆(ordinaryBorelStoneCoord R) ⁻¹'
      (closure (range (rawStoneEval R))) := by
    rintro y ⟨x,rfl⟩
    change ordinaryBorelStoneCoord R (rawStoneEval B x) ∈ closure (range (rawStoneEval R))
    rw [ordinaryBorelStoneCoord_eval]
    exact x.2
  have hmem (w : RawStoneSpace B) : ordinaryBorelStoneCoord R w.1 ∈
      closure (range (rawStoneEval R)) := (closure_minimal hSub hClosed) w.2
  exact ⟨fun w => ⟨ordinaryBorelStoneCoord R w.1,hmem w⟩,
    ((ordinaryBorelStoneCoord_continuous R).comp continuous_subtype_val).subtype_mk _⟩

theorem ordinaryBorelStoneReturn_hat (u : R.Event) :
    (ordinaryBorelStoneReturn R) ⁻¹' rawStoneHat R u = rawStoneHat B (ordinaryHatInBorel R u) := by
  ext w
  change ordinaryBorelStoneCoord R w.1 u=true ↔ w.1 (ordinaryHatInBorel R u)=true
  rfl

theorem ordinaryBorelStoneReturn_radon (ν : Measure S) [IsFiniteMeasure ν] [ν.Regular] :
    (physicalStoneRadon ν).1.val.map (ordinaryBorelStoneReturn R)=ν := by
  let L := (physicalStoneRadon ν).1.val
  letI : IsFiniteMeasure L := (physicalStoneRadon ν).1.2
  letI : L.Regular := (physicalStoneRadon ν).2
  let q := ordinaryBorelStoneReturn R
  letI : (L.map q).InnerRegular := Measure.InnerRegular.map_of_continuous q.continuous
  letI : (L.map q).Regular := regular_of_finite_innerRegular _
  apply finiteRegular_eq_of_clopen_basis _ _ (rawStoneHat_basis_all_clopens R)
  intro C hC
  obtain ⟨u,rfl⟩ := rawStoneHat_surj_clopen R hC
  change L.map q (rawStoneHat R u)=_
  rw [Measure.map_apply q.continuous.measurable (rawStoneHat_isClopen R u).isClosed.measurableSet,
    show q ⁻¹' rawStoneHat R u=_ from ordinaryBorelStoneReturn_hat R u]
  exact observationRadon_hat B (fun _ h => h) ν (ordinaryHatInBorel R u)

def ordinaryBorelStoneWeakReturn :
    WeakSpace ℝ (C(RawStoneSpace B,ℝ) →L[ℝ] ℝ) →L[ℝ]
    WeakSpace ℝ (C(S,ℝ) →L[ℝ] ℝ) :=
  WeakSpace.map ((ContinuousLinearMap.compL ℝ C(S,ℝ) C(RawStoneSpace B,ℝ) ℝ).flip
    (ContinuousMap.compCLM ℝ ℝ (ordinaryBorelStoneReturn R)))

theorem ordinaryBorelStoneWeakReturn_eq (ν : Measure S) [IsFiniteMeasure ν] [ν.Regular] :
    ordinaryBorelStoneWeakReturn R (physicalWeakRead ν)=Phi26.radonBanachWeak ν := by
  letI : IsFiniteMeasure (physicalStoneRadon ν).1.val := (physicalStoneRadon ν).1.2
  change ((Phi26.radonIntegralDual (physicalStoneRadon ν).1.val).comp
    (ContinuousMap.compCLM ℝ ℝ (ordinaryBorelStoneReturn R)))=Phi26.radonIntegralDual ν
  apply ContinuousLinearMap.ext
  intro f
  change (∫ x,f ((ordinaryBorelStoneReturn R) x) ∂(physicalStoneRadon ν).1.val) = ∫ x,f x ∂ν
  let a := (physicalStoneRadon ν).1.val
  let q := ordinaryBorelStoneReturn R
  have hm : a.map q=ν := ordinaryBorelStoneReturn_radon R ν
  have hi : AEStronglyMeasurable (⇑f) (a.map q) := f.continuous.measurable.aestronglyMeasurable
  rw [← integral_map q.continuous.measurable.aemeasurable hi,hm]

#print axioms ordinaryBorelStoneReturn_radon
#print axioms ordinaryBorelStoneWeakReturn_eq
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function Topology TopologicalSpace
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology symmDiff
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 850000

variable {Ω Y : Type*}
local instance ordinaryMainBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) := borel _
local instance ordinaryMainBorelSpace (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩
variable {M N R : ConcreteSetAlgebra Ω}

theorem ordinaryOutput_disjoint_iff_raw (hN : N.events⊆R.events)
    (u : ℕ→N.Event) :
    Pairwise (onFun Disjoint (fun n => (u n).1)) ↔
      Pairwise (onFun Disjoint (fun n => (rawStoneRestrict N hN) ⁻¹' rawStoneHat N (u n))) := by
  constructor
  · intro h a b hab
    have hI := rawStoneHat_order_iff N (u a) ⟨(u b).1ᶜ,N.compl_mem (u b).2⟩
    have hS : (u a).1⊆(u b).1ᶜ := fun x hx hxb => disjoint_left.mp (h hab) hx hxb
    have hd := hI.mpr hS
    rw [rawStoneHat_compl N (u b)] at hd
    exact (disjoint_left.mpr fun x hx hy => hd hx hy).preimage _
  · intro h a b hab
    apply disjoint_left.mpr
    intro x hxa hxb
    have hR (n : ℕ) :
        rawStonePoint R x ∈ (rawStoneRestrict N hN) ⁻¹' rawStoneHat N (u n) ↔ x∈(u n).1 := by
      rw [rawStoneRestrict_hat]
      exact rawStoneHat_at_point R _ _
    exact disjoint_left.mp (h hab) ((hR a).mpr hxa) ((hR b).mpr hxb)

/-- Printed 11.7.1, geo:p:join: the actual ordinary Boolean join, on its
nonmetrizable Stone compacta, and the Banach weak Radon body. -/
theorem printed_11_7_1_ordinary_join (hJ : IsActualOrdinaryJoin M N R)
    (P : Y→Measure (RawStoneSpace R)) [Nonempty Y]
    [∀ i, IsFiniteMeasure (P i)] [∀ i, (P i).Regular]
    (μ : Measure (RawStoneSpace M)) [IsFiniteMeasure μ]
    (hP : ∀ i, (P i).map (rawStoneRestrict M hJ.left_le)=μ)
    (hFull : GeneratedCompleteLiftFamily P (rawStoneRestrict M hJ.left_le) μ) :
    IsCompact (range (fun y => Phi26.radonBanachWeak (P y))) ↔
      ∀ C : ℕ→N.Event, Pairwise (onFun Disjoint (fun n => (C n).1)) →
        Tendsto (fun n => ⨆ y, P y ((rawStoneRestrict N hJ.right_le) ⁻¹' rawStoneHat N (C n)))
          atTop (𝓝 0) := by
  classical
  let p := rawStoneRestrict M hJ.left_le
  let q := rawStoneRestrict N hJ.right_le
  let A := ordinaryOutputAlgebra hJ.right_le
  have hp : Measurable p := p.continuous.measurable
  have hAm := ordinaryOutputAlgebra_measurable hJ.right_le
  constructor
  · intro hWeak C hDis
    let D (n : ℕ) := q ⁻¹' rawStoneHat N (C n)
    have hDm (n : ℕ) : MeasurableSet (D n) :=
      q.continuous.measurable (rawStoneHat_isClopen N (C n)).isClosed.measurableSet
    have hDd := (ordinaryOutput_disjoint_iff_raw hJ.right_le C).mp hDis
    apply tendsto_order.2
    constructor
    · intro a ha
      exact (not_lt_bot ha).elim
    · intro ε hε
      by_cases he : ε=⊤
      · filter_upwards with n
        rw [he]
        have hB (y : Y) : P y (D n)≤μ univ := by
          have hh := congrArg (fun z : Measure (RawStoneSpace M) => z univ) (hP y)
          have hh' : P y univ=μ univ := by
            change (P y).map p univ=μ univ at hh
            rwa [Measure.map_apply hp MeasurableSet.univ,preimage_univ] at hh
          exact (measure_mono (subset_univ _)).trans_eq hh'
        exact (iSup_le hB).trans_lt (measure_lt_top _ _)
      · have hε' : ε/2≠⊤ := ENNReal.div_ne_top he (by simp)
        obtain ⟨n,hn⟩ := Phi26.radonBanachWeak_uniform_disjoint P hWeak D hDm hDd
          (ε/2).toReal (ENNReal.toReal_pos (ENNReal.half_pos hε.ne').ne' hε')
        filter_upwards [eventually_ge_atTop n] with j hj
        change (⨆ y,P y (D j))<ε
        apply (iSup_le (fun y => ?_)).trans_lt (ENNReal.half_lt_self hε.ne' he)
        exact ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) hε').mp (hn j hj y)).le
  · intro hTest
    obtain ⟨U,hAnti,hR,hAR,hlo,hhi,hOk,_,_⟩ :=
      disjointObservations P hp μ hP hFull A hAm
        (Or.inr (fun y => ordinaryJoin_generated_density hJ (P y)))
    have hZero : μ (⋂ n,U n)=0 := by
      by_contra hn
      obtain ⟨r,hr0,hr⟩ := exists_between (bot_lt_iff_ne_bot.mpr hn)
      obtain ⟨C,hC⟩ := disjointObservations_sequence_above P hp μ hP hFull A hAm hAR hr
      choose u hu using fun n => (C.1 n).2
      have hU (n : ℕ) : q ⁻¹' rawStoneHat N (u n)=(C.1 n).1 :=
        (rawStoneRestrict_hat N hJ.right_le (u n)).trans (hu n)
      have hD : Pairwise (onFun Disjoint (fun n => q ⁻¹' rawStoneHat N (u n))) := by
        intro a b hab
        change Disjoint (q ⁻¹' rawStoneHat N (u a)) (q ⁻¹' rawStoneHat N (u b))
        rw [hU,hU]
        exact C.2 hab
      have ht := hTest u ((ordinaryOutput_disjoint_iff_raw hJ.right_le u).mpr hD)
      obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hr0)).exists
      rw [hU] at hn
      exact (not_lt_of_gt (hC n)) hn
    let L := ordinaryBorelStoneWeakReturn R
    have hWeak := (hOk.mpr hZero).image L.continuous
    have hRange : L '' range (fun y => physicalWeakRead (P y)) =
        range (fun y => Phi26.radonBanachWeak (P y)) := by
      rw [← range_comp]
      congr 1
      funext y
      exact ordinaryBorelStoneWeakReturn_eq R (P y)
    rwa [hRange] at hWeak

#print axioms ordinaryOutput_disjoint_iff_raw
#print axioms printed_11_7_1_ordinary_join
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function Topology TopologicalSpace
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology symmDiff
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

variable {Ω Y : Type*}
local instance ordinaryLiteralBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) := borel _
local instance ordinaryLiteralBorelSpace (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩
variable {M N R : ConcreteSetAlgebra Ω}

theorem printed_11_7_1_ordinary_join_real (hJ : IsActualOrdinaryJoin M N R)
    (P : Y→Measure (RawStoneSpace R)) [Nonempty Y]
    [∀ i, IsFiniteMeasure (P i)] [∀ i, (P i).Regular]
    (μ : Measure (RawStoneSpace M)) [IsFiniteMeasure μ]
    (hP : ∀ i, (P i).map (rawStoneRestrict M hJ.left_le)=μ)
    (hFull : GeneratedCompleteLiftFamily P (rawStoneRestrict M hJ.left_le) μ) :
    IsCompact (range (fun y => Phi26.radonBanachWeak (P y))) ↔
      ∀ C : ℕ→N.Event, Pairwise (onFun Disjoint (fun n => (C n).1)) →
        Tendsto (fun n => ⨆ y, (P y).real ((rawStoneRestrict N hJ.right_le) ⁻¹' rawStoneHat N (C n)))
          atTop (𝓝 0) := by
  rw [printed_11_7_1_ordinary_join hJ P μ hP hFull]
  let p := rawStoneRestrict M hJ.left_le
  let q := rawStoneRestrict N hJ.right_le
  have hp : Measurable p := p.continuous.measurable
  have hMass (y : Y) : P y univ=μ univ := by
    have hh := congrArg (fun ρ : Measure (RawStoneSpace M) => ρ univ) (hP y)
    change (P y).map p univ=μ univ at hh
    rwa [Measure.map_apply hp MeasurableSet.univ,preimage_univ] at hh
  have hFin (C : ℕ→N.Event) (n : ℕ) : (⨆ y, P y (q ⁻¹' rawStoneHat N (C n)))≠⊤ :=
    ne_top_of_le_ne_top (measure_ne_top μ univ)
      (iSup_le (fun y => (measure_mono (subset_univ _)).trans_eq (hMass y)))
  have he (C : ℕ→N.Event) (n : ℕ) : (⨆ y, P y (q ⁻¹' rawStoneHat N (C n))).toReal=
      ⨆ y, (P y).real (q ⁻¹' rawStoneHat N (C n)) :=
    ENNReal.toReal_iSup (fun y => measure_ne_top _ _)
  constructor
  · intro h C hd
    have ht := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞)≠⊤)).comp (h C hd)
    change Tendsto (fun n => (⨆ y,P y (q ⁻¹' rawStoneHat N (C n))).toReal)
      atTop (𝓝 ((0:ℝ≥0∞).toReal)) at ht
    simp_rw [he,ENNReal.toReal_zero] at ht
    exact ht
  · intro h C hd
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h C hd)
    have hEq (n : ℕ) :
        ENNReal.ofReal (⨆ y,(P y).real (q ⁻¹' rawStoneHat N (C n))) =
          ⨆ y,P y (q ⁻¹' rawStoneHat N (C n)) := by
      rw [← he,ENNReal.ofReal_toReal (hFin C n)]
    change Tendsto (fun n => ENNReal.ofReal (⨆ y,(P y).real (q ⁻¹' rawStoneHat N (C n))))
      atTop (𝓝 (ENNReal.ofReal 0)) at ht
    simp_rw [hEq,ENNReal.ofReal_zero] at ht
    exact ht

#print axioms printed_11_7_1_ordinary_join_real
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function Topology TopologicalSpace
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology symmDiff
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 750000

variable {K I : Type*} [TopologicalSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

theorem ordinary_finite_regular_of_ac {ν ρ : Measure K} [IsFiniteMeasure ν]
    [IsFiniteMeasure ρ] [ρ.Regular] (h : ν≪ρ) : ν.Regular := by
  let f := ν.rnDeriv ρ
  let a (n : ℕ) (x : K) := min (f x) (n:ℝ≥0∞)
  let v (n : ℕ) := ρ.withDensity (a n)
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hm (n : ℕ) : Measurable (a n) := hf.min measurable_const
  have hMono : Monotone a := fun i j hij x => min_le_min_left _ (by exact_mod_cast hij)
  have hEq (x : K) : (⨆ n,a n x)=f x := by
    apply le_antisymm (iSup_le fun n => min_le_left _ _) ?_
    by_contra! hn
    obtain ⟨r,hr1,hr2⟩ := exists_between hn
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hr2)
    exact (not_le_of_gt (lt_min hr2 hn)) ((le_iSup (fun n => a n x) n).trans hr1.le)
  have hρ : ρ.withDensity f=ν := Measure.withDensity_rnDeriv_eq _ _ h
  have hv (n : ℕ) : v n≤ν := by
    rw [← hρ]
    exact withDensity_mono (Eventually.of_forall fun _ => min_le_left _ _)
  have hsum (C : Set K) (hC : MeasurableSet C) : ν C=⨆ n,v n C := by
    rw [← hρ,withDensity_apply _ hC]
    have hh : (fun x => f x)=(fun x => ⨆ n,a n x) := funext fun x => (hEq x).symm
    rw [hh,lintegral_iSup hm hMono]
    exact iSup_congr fun n => (withDensity_apply _ hC).symm
  have hReg (n : ℕ) : (v n).Regular := by
    have hle : v n≤(n:ℝ≥0∞) • ρ := by
      rw [← withDensity_const]
      exact withDensity_mono (Eventually.of_forall fun _ => min_le_right _ _)
    letI : ((n:ℝ≥0∞)•ρ).Regular := Measure.Regular.smul (by simp)
    letI : IsFiniteMeasure ((n:ℝ≥0∞)•ρ) := ⟨by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
    exact regular_of_le_finite_regular hle
  letI : ν.InnerRegular := ⟨by
    intro C hC r hr
    rw [hsum C hC] at hr
    obtain ⟨n,hn⟩ := lt_iSup_iff.mp hr
    letI : IsFiniteMeasure (v n) := isFiniteMeasure_of_le _ (hv n)
    letI : (v n).Regular := hReg n
    obtain ⟨K,hKC,hK,hrK⟩ := MeasurableSet.exists_lt_isCompact hC hn
    exact ⟨K,hKC,hK,hrK.trans_le (hv n K)⟩⟩
  exact regular_of_finite_innerRegular _

/-- Countable control introduced by the abstract physical-family engine
does not enlarge the physical Radon measure lattice in the ordinary join. -/
theorem ordinary_finite_regular_of_generated (P : I→Measure K)
    [∀ i, IsFiniteMeasure (P i)] [∀ i, (P i).Regular]
    (ν : Measure K) [IsFiniteMeasure ν] (h : CountablyGeneratedAC P ν) : ν.Regular := by
  obtain ⟨a,ha,hRow⟩ := generatedAC_principal_pieces P ν h
  have hLe (n : ℕ) : a n≤ν := (Measure.le_sum a n).trans_eq ha
  letI (n : ℕ) : IsFiniteMeasure (a n) := isFiniteMeasure_of_le _ (hLe n)
  letI (n : ℕ) : (a n).Regular := by
    rcases hRow n with h0 | ⟨i,hi⟩
    · rw [h0]
      infer_instance
    · exact ordinary_finite_regular_of_ac hi
  have hIR : ν.InnerRegular := ha ▸ (inferInstance : (Measure.sum a).InnerRegular)
  letI : ν.InnerRegular := hIR
  exact regular_of_finite_innerRegular ν

#print axioms ordinary_finite_regular_of_ac
#print axioms ordinary_finite_regular_of_generated
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function Topology TopologicalSpace
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000

variable {Ω I : Type*}
local instance ordinaryFamilyBorel (A : ConcreteSetAlgebra Ω) : MeasurableSpace (RawStoneSpace A) := borel _
local instance ordinaryFamilyBorelSpace (A : ConcreteSetAlgebra Ω) : BorelSpace (RawStoneSpace A) := ⟨rfl⟩
variable {M N R : ConcreteSetAlgebra Ω}

/-- Every physical lift with fixed marginal in the full positive band
generated by the specified Radon measures. No a priori common control. -/
abbrev OrdinaryRadonBandLifts (G : I→Measure (RawStoneSpace R))
    (p : RawStoneSpace R→RawStoneSpace M) (μ : Measure (RawStoneSpace M)) :=
  {ν : FiniteMeasure (RawStoneSpace R) //
    CountablyGeneratedAC G (ν : Measure (RawStoneSpace R)) ∧ (ν : Measure (RawStoneSpace R)).map p=μ}

def ordinaryRadonBandLiftLaw (G : I→Measure (RawStoneSpace R))
    (p : RawStoneSpace R→RawStoneSpace M) (μ : Measure (RawStoneSpace M))
    (i : OrdinaryRadonBandLifts G p μ) : Measure (RawStoneSpace R) := i.1.val

instance ordinaryRadonBandLiftLaw_finite (G : I→Measure (RawStoneSpace R))
    (p : RawStoneSpace R→RawStoneSpace M) (μ : Measure (RawStoneSpace M))
    (i : OrdinaryRadonBandLifts G p μ) :
    IsFiniteMeasure (ordinaryRadonBandLiftLaw G p μ i) := i.1.2

/-- The exact printed real-valued criterion for a nonempty full
Radon band family, exhibited directly as all fixed-marginal lifts. -/
theorem printed_11_7_1_ordinary_join_full_band (hJ : IsActualOrdinaryJoin M N R)
    (G : I→Measure (RawStoneSpace R)) [∀ i, IsFiniteMeasure (G i)] [∀ i, (G i).Regular]
    (μ : Measure (RawStoneSpace M)) [IsFiniteMeasure μ]
    [Nonempty (OrdinaryRadonBandLifts G (rawStoneRestrict M hJ.left_le) μ)] :
    let P := ordinaryRadonBandLiftLaw G (rawStoneRestrict M hJ.left_le) μ
    IsCompact (range (fun y => Phi26.radonBanachWeak (P y))) ↔
      ∀ C : ℕ→N.Event, Pairwise (onFun Disjoint (fun n => (C n).1)) →
        Tendsto (fun n => ⨆ y, (P y).real ((rawStoneRestrict N hJ.right_le) ⁻¹' rawStoneHat N (C n)))
          atTop (𝓝 0) := by
  intro P
  let p := rawStoneRestrict M hJ.left_le
  let T := OrdinaryRadonBandLifts G p μ
  letI (i : T) : (P i).Regular := ordinary_finite_regular_of_generated G (P i) i.2.1
  have hP (i : T) : (P i).map p=μ := i.2.2
  have hFull : GeneratedCompleteLiftFamily P p μ := by
    intro ν hν hGen hM
    exact ⟨⟨⟨ν,hν⟩,hGen.of_generators (fun i : T => i.2.1),hM⟩,rfl⟩
  exact printed_11_7_1_ordinary_join_real hJ P μ hP hFull

#print axioms printed_11_7_1_ordinary_join_full_band
end
end InvariantsAndUniversality.MeasureGeometry
