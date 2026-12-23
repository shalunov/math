
module
public import PrintedThresholdUpperChannel
import all PrintedThresholdUpperChannel
import all MetricDecoding
public import Mathlib.MeasureTheory.Order.Lattice
public section
open MeasureTheory Set Filter Function
open InvariantsAndUniversality.StatisticalExperiments InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section BlackwellOrder
variable {I X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The Blackwell order of the book, given by actual positive mass-preserving
real-linear maps of signed generated bands rather than physical kernels. -/
def ExperimentLE (P : I → Measure X) (Q : I → Measure Y)
    [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (Q i)] : Prop :=
  ∃ L : signedGeneratedBand Q →ₗ[ℝ] signedGeneratedBand P,SignedMassLeftInverse P Q L

theorem experimentLE_comp {P : I→Measure X} {Q : I→Measure Y} {R : I→Measure Z}
    [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (Q i)] [∀ i,IsFiniteMeasure (R i)]
    (hPQ : ExperimentLE P Q) (hQR : ExperimentLE Q R) : ExperimentLE P R := by
  obtain ⟨L,hL⟩ := hPQ
  obtain ⟨M,hM⟩ := hQR
  refine ⟨L.comp M,⟨?_,?_,?_⟩⟩
  · intro a ha
    exact hL.positive _ (hM.positive _ ha)
  · intro a
    exact (hL.mass (M a)).trans (hM.mass a)
  · intro i
    change (L (M _)).val = _
    have he : M ⟨(R i).toSignedMeasure,signed_toSignedMeasure_mem _ _ (CountablyGeneratedAC.generator _ i)⟩ =
        ⟨(Q i).toSignedMeasure,signed_toSignedMeasure_mem _ _ (CountablyGeneratedAC.generator _ i)⟩ :=
      Subtype.ext (hM.row i)
    rw [he]
    exact hL.row i

theorem experimentLE_refl (P : I→Measure X) [∀ i,IsFiniteMeasure (P i)] : ExperimentLE P P :=
  ⟨LinearMap.id,⟨fun _ h=>h,fun _=>rfl,fun _=>rfl⟩⟩

theorem experimentLE_pair_distance {P : I→Measure X} {Q : I→Measure Y}
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
    (h : ExperimentLE P Q) (i j : I) : overlapDistance (P i) (P j)≤overlapDistance (Q i) (Q j) := by
  obtain ⟨L,hL⟩ := h
  let D := signedBandArrow L hL.positive
  let M := Q i⊓Q j
  letI : IsFiniteMeasure M := isFiniteMeasure_of_le _ (show M≤Q i from inf_le_left)
  have hM : CountablyGeneratedAC Q M := (CountablyGeneratedAC.generator Q i).mono inf_le_left
  have hmap : D.map M≤P i⊓P j := le_inf
    ((D.map_mono_finite P Q (show M≤Q i from inf_le_left)).trans_eq
      (signedMassLeftInverse_arrow_row L hL i))
    ((D.map_mono_finite P Q (show M≤Q j from inf_le_right)).trans_eq
      (signedMassLeftInverse_arrow_row L hL j))
  have hle : M univ≤(P i⊓P j) univ :=
    (signedMassLeftInverse_arrow_mass L hL M hM).symm.le.trans (hmap _)
  simp only [overlapDistance,measure_univ,ENNReal.toReal_one]
  have ht : (P i⊓P j) univ≠∞ :=
    ne_top_of_le_ne_top (measure_ne_top (P i) _) ((show P i⊓P j≤P i from inf_le_left) univ)
  exact sub_le_sub_left (ENNReal.toReal_mono ht hle) _

theorem experimentLE_pair_meet_mass {P : I→Measure X} {Q : I→Measure Y}
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
    (h : ∀ i j,overlapDistance (P i) (P j)=overlapDistance (Q i) (Q j)) :
    ∀ i j,(Q i⊓Q j) univ=(P i⊓P j) univ := by
  intro i j
  have h' := h i j
  simp only [overlapDistance,measure_univ,ENNReal.toReal_one] at h'
  have hP : (P i⊓P j) univ≠∞ := ne_top_of_le_ne_top (measure_ne_top (P i) _) ((show P i⊓P j≤P i from inf_le_left) univ)
  have hQ : (Q i⊓Q j) univ≠∞ := ne_top_of_le_ne_top (measure_ne_top (Q i) _) ((show Q i⊓Q j≤Q i from inf_le_left) univ)
  apply (ENNReal.toReal_eq_toReal_iff' hQ hP).mp
  linarith

theorem experimentLE_finite_meet_mass {P : I→Measure X} {Q : I→Measure Y}
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
    (h : ExperimentLE P Q)
    (hTV : ∀ i j,overlapDistance (P i) (P j)=overlapDistance (Q i) (Q j))
    (F : Finset I) (hF : F.Nonempty) :
    stateMeet P F hF univ=stateMeet Q F hF univ := by
  obtain ⟨L,hL⟩ := h
  let D := signedBandArrow L hL.positive
  have hm := positiveArrow_finite_meet P Q D (signedMassLeftInverse_arrow_row L hL)
    (signedMassLeftInverse_arrow_mass L hL) (experimentLE_pair_meet_mass hTV) F hF
  have hBand : CountablyGeneratedAC Q (stateMeet Q F hF) :=
    (CountablyGeneratedAC.generator Q hF.choose).mono (stateMeet_le Q F hF hF.choose_spec)
  change (stateMeet P F hF) univ=_
  rw [← hm]
  exact signedMassLeftInverse_arrow_mass L hL _ hBand

end BlackwellOrder

section ThresholdOrder
variable {I X Y : Type*} [Nonempty I] [MeasurableSpace X] [MeasurableSpace Y]
local instance intervalCubeBorel : MeasurableSpace (ThresholdCube I) := borel _
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩
variable (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)]

local instance intervalThresholdProbability (i : I) :
    IsProbabilityMeasure (thresholdExperiment P i) :=
  thresholdExperiment_probability P i

theorem experimentLE_threshold : ExperimentLE P (thresholdExperiment P) :=
  (signedThresholdChannel_own P).exists

theorem thresholdExperiment_pair_distance (i j : I) :
    overlapDistance (P i) (P j)=overlapDistance (thresholdExperiment P i) (thresholdExperiment P j) := by
  classical
  have h := thresholdExperiment_meet_mass P ({i,j}:Finset I) ⟨i,Finset.mem_insert_self i _⟩
  rw [stateMeet_pair, stateMeet_pair] at h
  simp [overlapDistance, h]

theorem information_interval_iff (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (Q i)] :
    (ExperimentLE P Q ∧ ∀ i j,overlapDistance (P i) (P j)=overlapDistance (Q i) (Q j)) ↔
    (ExperimentLE P Q ∧ ExperimentLE Q (thresholdExperiment P)) := by
  constructor
  · rintro ⟨hd,h⟩
    exact ⟨hd,(printed_overlap_determines_upper_channel P Q (experimentLE_finite_meet_mass hd h)).exists⟩
  · rintro ⟨ha,hb⟩
    exact ⟨ha,fun i j=>le_antisymm (experimentLE_pair_distance ha i j)
      ((experimentLE_pair_distance hb i j).trans_eq (thresholdExperiment_pair_distance P i j).symm)⟩

#print axioms information_interval_iff
end ThresholdOrder

section PositiveFiniteMenu
variable {A X : Type*} [Fintype A] [Nonempty A] [MeasurableSpace X]

def finiteMenuJoin (m : A→Measure X) : Measure X :=
  Finset.univ.sup' Finset.univ_nonempty m

theorem finiteMenu_le (m : A→Measure X) (a : A) : m a≤finiteMenuJoin m :=
  Finset.le_sup' m (Finset.mem_univ a)

theorem finiteMenuJoin_le (m : A→Measure X) (b : Measure X) (h : ∀ a,m a≤b) :
    finiteMenuJoin m≤b := (Finset.sup'_le_iff Finset.univ_nonempty m).mpr (fun a _=>h a)

theorem finiteMenuJoin_le_sum (m : A→Measure X) :
    finiteMenuJoin m≤∑ a,m a :=
  finiteMenuJoin_le m _ (fun a=>Finset.single_le_sum (fun _ _=>bot_le) (Finset.mem_univ a))

instance finiteMenuJoin_finite (m : A→Measure X) [∀ a,IsFiniteMeasure (m a)] :
    IsFiniteMeasure (finiteMenuJoin m) := isFiniteMeasure_of_le _ (finiteMenuJoin_le_sum m)

def finiteMenuDensity (m : A→Measure X) (r : Measure X) (x : X) : ℝ≥0∞ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a=>(m a).rnDeriv r x)

theorem finiteMenuDensity_measurable (m : A→Measure X) (r : Measure X) :
    Measurable (finiteMenuDensity m r) := by
  have hm : Measurable (Finset.univ.sup' Finset.univ_nonempty
      (fun a=>(m a).rnDeriv r)) := Finset.measurable_sup' _ (fun a _=>Measure.measurable_rnDeriv _ _)
  have he : (Finset.univ.sup' Finset.univ_nonempty (fun a=>(m a).rnDeriv r))=finiteMenuDensity m r := by
    funext x
    rw [Finset.sup'_apply]
    rfl
  exact he ▸ hm

theorem finiteMenuJoin_withDensity (m : A→Measure X) [∀ a,IsFiniteMeasure (m a)]
    (r : Measure X) [IsFiniteMeasure r] (h : ∀ a,m a≪r) :
    finiteMenuJoin m=r.withDensity (finiteMenuDensity m r) := by
  let b := finiteMenuJoin m
  have hb : b≪r := (finiteMenuJoin_le_sum m).absolutelyContinuous.trans (by
    rw [← Measure.sum_fintype]
    exact Measure.absolutelyContinuous_sum_left h)
  have hb' : b=r.withDensity (b.rnDeriv r) := (Measure.withDensity_rnDeriv_eq b r hb).symm
  apply le_antisymm
  · apply finiteMenuJoin_le
    intro a
    have hle : ∀ᵐ x ∂r,(m a).rnDeriv r x≤finiteMenuDensity m r x :=
      Eventually.of_forall fun x=>Finset.le_sup' (fun a=>(m a).rnDeriv r x) (Finset.mem_univ a)
    exact (Measure.withDensity_rnDeriv_eq _ _ (h a)).symm.le.trans (withDensity_mono hle)
  · change r.withDensity (finiteMenuDensity m r)≤b
    have hle : ∀ᵐ x ∂r, ∀ a,(m a).rnDeriv r x≤b.rnDeriv r x :=
      ae_all_iff.mpr (fun a=>finite_rnDeriv_mono_of_ac (h a) hb (finiteMenu_le m a))
    rw [hb']
    exact withDensity_mono (hle.mono (fun x hx =>
      (Finset.sup'_le_iff Finset.univ_nonempty (fun a=>(m a).rnDeriv r x)).mpr (fun a _=>hx a)))

/-- A deterministic physically measurable choice from the finite menu, with no
countable-generation or standard-space hypothesis on the observation space. -/
abbrev FiniteDecisionRule (A X : Type*) [MeasurableSpace X] :=
  {d : X→A // ∀ a : A,MeasurableSet (d ⁻¹' {a})}

def finiteMenuDecisionValue (m : A→Measure X) (d : FiniteDecisionRule A X) : ℝ≥0∞ :=
  ∑ a, m a (d.val ⁻¹' {a})

theorem finiteDecisionRule_covers (d : FiniteDecisionRule A X) :
    (⋃ a,d.val ⁻¹' {a})=univ := by
  ext x
  simp only [mem_iUnion,mem_preimage,mem_singleton_iff,mem_univ, iff_true]
  exact ⟨d.val x,rfl⟩

theorem finiteDecisionRule_disjoint (d : FiniteDecisionRule A X) :
    Pairwise (Disjoint on fun a=>d.val ⁻¹' {a}) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hab ((show d.val x=a from hx).symm.trans (show d.val x=b from hy))

theorem finiteDecisionRule_sum_mass (μ : Measure X) (d : FiniteDecisionRule A X) :
    ∑ a, μ (d.val ⁻¹' {a})=μ univ := by
  have h := measure_iUnion (μ := μ) (finiteDecisionRule_disjoint d) d.2
  rw [tsum_fintype,finiteDecisionRule_covers d] at h
  exact h.symm

theorem finiteMenuDecisionValue_le (m : A→Measure X) (d : FiniteDecisionRule A X) :
    finiteMenuDecisionValue m d≤finiteMenuJoin m univ := by
  unfold finiteMenuDecisionValue
  rw [← finiteDecisionRule_sum_mass (finiteMenuJoin m) d]
  exact Finset.sum_le_sum fun a _=>(finiteMenu_le m a) _

theorem measurable_finiteMenu_argmax (m : A→Measure X) (r : Measure X) :
    ∃ d : FiniteDecisionRule A X, ∀ x,(m (d.val x)).rnDeriv r x=finiteMenuDensity m r x := by
  classical
  let f (a : A) := (m a).rnDeriv r
  let g := finiteMenuDensity m r
  let l : A≃Fin (Fintype.card A) := Fintype.equivFin A
  let U (n : ℕ) : Set X := {x | ∃ a,l a=n ∧ f a x=g x}
  have hU (n : ℕ) : MeasurableSet (U n) := by
    have he : U n=⋃ a : A, ⋃ (_h : (l a:ℕ)=n),{x | f a x=g x} := by ext x; simp [U]
    rw [he]
    exact MeasurableSet.iUnion (fun a=>MeasurableSet.iUnion fun _=>
      measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) (finiteMenuDensity_measurable m r))
  have hex (x : X) : ∃ n,x∈U n := by
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ:Finset A))
      Finset.univ_nonempty (fun a=>f a x)
    exact ⟨l a,⟨a,rfl,ha.symm⟩⟩
  let n (x : X) := Nat.find (hex x)
  have hn (x : X) : x∈U (n x) := Nat.find_spec (hex x)
  choose d hd using hn
  refine ⟨⟨d,?_⟩,fun x=>(hd x).2⟩
  intro a
  have hEq : d ⁻¹' {a}=disjointed U (l a).val := by
    ext x
    rw [disjointed_eq_inter_compl]
    simp only [mem_preimage,mem_singleton_iff,mem_inter_iff,mem_iInter,mem_compl_iff]
    constructor
    · rintro rfl
      refine ⟨?_,fun j hj hjx=>?_⟩
      · rw [(hd x).1]
        exact Nat.find_spec (hex x)
      · rw [(hd x).1] at hj
        exact (not_lt_of_ge (Nat.find_min' (hex x) hjx)) hj
    · rintro ⟨hx,hlo⟩
      apply l.injective
      apply Fin.ext
      rw [(hd x).1]
      exact le_antisymm (Nat.find_min' (hex x) hx) (not_lt.mp (fun hh=>hlo _ hh (Nat.find_spec (hex x))))
  rw [hEq]
  exact MeasurableSet.disjointed hU _

theorem finiteMenuDecisionValue_attained (m : A→Measure X) [∀ a,IsFiniteMeasure (m a)] :
    ∃ d : FiniteDecisionRule A X,finiteMenuDecisionValue m d=finiteMenuJoin m univ := by
  let r := ∑ a,m a
  have hr : ∀ a,m a≪r := fun a=>
    (show m a≤r from Finset.single_le_sum (fun _ _=>bot_le) (Finset.mem_univ a)).absolutelyContinuous
  obtain ⟨d,hd⟩ := measurable_finiteMenu_argmax m r
  refine ⟨d,?_⟩
  unfold finiteMenuDecisionValue
  rw [← finiteDecisionRule_sum_mass (finiteMenuJoin m) d]
  apply Finset.sum_congr rfl
  intro a ha
  have hE := d.2 a
  rw [finiteMenuJoin_withDensity m r hr,← Measure.withDensity_rnDeriv_eq _ _ (hr a),
    withDensity_apply _ hE,withDensity_apply _ hE]
  apply lintegral_congr_ae (ae_restrict_of_forall_mem hE (fun x hx=>?_))
  have he : d.val x=a := hx
  simpa only [he] using hd x

#print axioms finiteMenuDecisionValue_attained
end PositiveFiniteMenu

section RandomizedFiniteMenus
variable {A J I X Y : Type*} [Fintype A] [Nonempty A] [Fintype J] [MeasurableSpace X] [MeasurableSpace Y]

structure FiniteRandomizedDecision (A X : Type*) [Fintype A] [MeasurableSpace X] where
  weight : A→X→ℝ≥0∞
  measurable : ∀ a,Measurable (weight a)
  total : ∀ x,∑ a,weight a x=1

def FiniteDecisionRule.asRandomized (d : FiniteDecisionRule A X) :
    FiniteRandomizedDecision A X where
  weight a := (d.val ⁻¹' {a}).indicator 1
  measurable a := measurable_const.indicator (d.2 a)
  total x := by
    classical
    have he : ∀ a : A,(d.val ⁻¹' {a}).indicator (1 : X→ℝ≥0∞) x=if a=d.val x then 1 else 0 := by
      intro a
      by_cases hx:a=d.val x
      · simp [hx]
      · simp [hx,Ne.symm hx]
    simp_rw [he]
    simp

theorem randomized_weight_le_one (d : FiniteRandomizedDecision A X) (a : A) (x : X) :
    d.weight a x≤1 := by
  rw [← d.total x]
  exact Finset.single_le_sum (f := fun j=>d.weight j x) (fun _ _=>by positivity) (Finset.mem_univ a)

theorem randomized_lintegral_finite (d : FiniteRandomizedDecision A X) (μ : Measure X) [IsFiniteMeasure μ]
    (a : A) : (∫⁻ x,d.weight a x ∂μ)≠∞ :=
  ne_top_of_le_ne_top (by simp)
    (lintegral_mono (randomized_weight_le_one d a))

theorem randomized_lintegral_sum (d : FiniteRandomizedDecision A X) (μ : Measure X) :
    ∑ a,(∫⁻ x,d.weight a x ∂μ)=μ univ := by
  rw [← lintegral_finsetSum _ (fun a _=>d.measurable a)]
  simp_rw [d.total,lintegral_const,one_mul]

theorem randomized_finiteMenu_bound
    (m : A→Measure X) (d : FiniteRandomizedDecision A X) :
    ∑ a,(∫⁻ x,d.weight a x ∂m a)≤finiteMenuJoin m univ := by
  rw [← randomized_lintegral_sum d (finiteMenuJoin m)]
  exact Finset.sum_le_sum (fun a _=>lintegral_mono' (finiteMenu_le m a) le_rfl)

theorem randomized_of_deterministic_score (m : A→Measure X) (d : FiniteDecisionRule A X) :
    ∑ a,(∫⁻ x,d.asRandomized.weight a x ∂m a)=finiteMenuDecisionValue m d := by
  unfold finiteMenuDecisionValue
  apply Finset.sum_congr rfl
  intro a _
  change (∫⁻ x,(d.val ⁻¹' {a}).indicator 1 x ∂m a)=_
  exact lintegral_indicator_one (d.2 a)

def finiteActionPayoff (P : I→Measure X) (f : J→I) (w : J→A→ℝ≥0) (a : A) : Measure X :=
  ∑ i,w i a • P (f i)

instance finiteActionPayoff_finite (P : I→Measure X) [∀ i,IsFiniteMeasure (P i)]
    (f : J→I) (w : J→A→ℝ≥0) (a : A) : IsFiniteMeasure (finiteActionPayoff P f w a) := by
  unfold finiteActionPayoff
  infer_instance

theorem CountablyGeneratedAC.finset_add {B : I→Measure X} {L : Type*}
    (F : Finset L) (m : L→Measure X)
    (h : ∀ j∈F,CountablyGeneratedAC B (m j)) :
    CountablyGeneratedAC B (∑ j∈F,m j) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using CountablyGeneratedAC.zero B
  | @insert a F ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a F)).add (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

theorem finiteActionPayoff_mem (P : I→Measure X) (f : J→I) (w : J→A→ℝ≥0) (a : A) :
    CountablyGeneratedAC P (finiteActionPayoff P f w a) :=
  CountablyGeneratedAC.finset_add _ _ (fun i _=>(CountablyGeneratedAC.generator P (f i)).smul (w i a))

theorem experimentLE_positiveMenu (P : I→Measure X) (Q : I→Measure Y)
    [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (Q i)]
    (h : ExperimentLE P Q) (f : J→I) (w : J→A→ℝ≥0) :
    finiteMenuJoin (finiteActionPayoff P f w) univ≤finiteMenuJoin (finiteActionPayoff Q f w) univ := by
  obtain ⟨L,hL⟩ := h
  let D := signedBandArrow L hL.positive
  let m := finiteActionPayoff Q f w
  let a := finiteMenuJoin m
  have hA : CountablyGeneratedAC Q a :=
    (CountablyGeneratedAC.finset_add Finset.univ m (fun k _=>finiteActionPayoff_mem Q f w k)).mono
      (finiteMenuJoin_le_sum m)
  have he (i : A) : D.map (m i)=finiteActionPayoff P f w i := by
    unfold m finiteActionPayoff
    rw [D.map_finset_sum_finite P Q]
    exact Finset.sum_congr rfl (fun j _=>by rw [D.smul,signedMassLeftInverse_arrow_row L hL])
  have hl : finiteMenuJoin (finiteActionPayoff P f w)≤D.map a :=
    finiteMenuJoin_le _ _ (fun i=>(he i).symm.le.trans (D.map_mono_finite P Q (finiteMenu_le m i)))
  exact (hl univ).trans_eq (signedMassLeftInverse_arrow_mass L hL a hA)

end RandomizedFiniteMenus

section ArbitraryRealUtilities
variable {A J I X Y : Type*} [Fintype A] [Nonempty A] [Fintype J] [MeasurableSpace X] [MeasurableSpace Y]

def decisionUtilityShift (u : J→A→ℝ) : ℝ := ∑ a,∑ i,|u i a|

theorem decisionUtilityShift_nonnegative (u : J→A→ℝ) (i : J) (a : A) :
    0≤u i a+decisionUtilityShift u := by
  have hA : |u i a|≤∑ j,|u j a| :=
    Finset.single_le_sum (f := fun j=>|u j a|) (fun _ _=>abs_nonneg _) (Finset.mem_univ i)
  have hB : ∑ j,|u j a|≤decisionUtilityShift u :=
    Finset.single_le_sum (f := fun b=>∑ j,|u j b|)
      (fun _ _=>Finset.sum_nonneg fun _ _=>abs_nonneg _) (Finset.mem_univ a)
  linarith [neg_abs_le (u i a),hA.trans hB]

def shiftedDecisionWeights (π : J→ℝ≥0) (u : J→A→ℝ) (i : J) (a : A) : ℝ≥0 :=
  π i * (u i a+decisionUtilityShift u).toNNReal

def finiteDecisionUtility (P : I→Measure X) (f : J→I) (π : J→ℝ≥0) (u : J→A→ℝ)
    (d : FiniteRandomizedDecision A X) : ℝ :=
  ∑ a,∑ i,(π i:ℝ) * u i a * (∫⁻ x,d.weight a x ∂P (f i)).toReal

theorem positiveDecisionUtility_smul_lintegral
    (P : I→Measure X) (f : J→I) (w : J→A→ℝ≥0) (d : FiniteRandomizedDecision A X) (a : A) :
    (∫⁻ x,d.weight a x ∂finiteActionPayoff P f w a)
      = ∑ i,(w i a:ℝ≥0∞)*(∫⁻ x,d.weight a x ∂P (f i)) := by
  rw [finiteActionPayoff,lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_smul_measure]
  rfl

theorem positiveDecisionUtility_toReal
    (P : I→Measure X) [∀ i,IsFiniteMeasure (P i)] (f : J→I) (w : J→A→ℝ≥0)
    (d : FiniteRandomizedDecision A X) :
    (∑ a,(∫⁻ x,d.weight a x ∂finiteActionPayoff P f w a)).toReal
      = ∑ a,∑ i,(w i a:ℝ)*(∫⁻ x,d.weight a x ∂P (f i)).toReal := by
  rw [ENNReal.toReal_sum (fun a _=>randomized_lintegral_finite d _ a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [positiveDecisionUtility_smul_lintegral,
    ENNReal.toReal_sum (fun i _=>ENNReal.mul_ne_top ENNReal.coe_ne_top (randomized_lintegral_finite d _ a))]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal]

theorem finiteDecisionUtility_shift (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)]
    (f : J→I) (π : J→ℝ≥0) (u : J→A→ℝ) (d : FiniteRandomizedDecision A X) :
    (∑ a,(∫⁻ x,d.weight a x ∂finiteActionPayoff P f (shiftedDecisionWeights π u) a)).toReal
       = finiteDecisionUtility P f π u d + decisionUtilityShift u * (∑ i,(π i:ℝ)) := by
  let l (a : A) (i : J) := (∫⁻ x,d.weight a x ∂P (f i)).toReal
  let c := decisionUtilityShift u
  have hrow (i : J) : ∑ a,l a i=1 := by
    unfold l
    rw [← ENNReal.toReal_sum (fun a _=>randomized_lintegral_finite d (P (f i)) a),
      randomized_lintegral_sum,measure_univ,ENNReal.toReal_one]
  have hs : ∑ a,∑ i,((π i:ℝ)*c)*l a i=c*(∑ i,(π i:ℝ)) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum,hrow,mul_one,mul_comm]
  rw [positiveDecisionUtility_toReal]
  have he : ∀ a i,(↑(shiftedDecisionWeights π u i a):ℝ)*l a i
      = (π i:ℝ)*u i a*l a i + ((π i:ℝ)*c)*l a i := by
    intro a i
    simp only [shiftedDecisionWeights,NNReal.coe_mul,Real.coe_toNNReal _ (decisionUtilityShift_nonnegative u i a),c]
    ring
  change (∑ a,∑ i,(↑(shiftedDecisionWeights π u i a):ℝ)*l a i)=_
  simp_rw [he,Finset.sum_add_distrib]
  rw [hs]
  rfl

/-- The maximum expected utility of the book's finite decision problem,
including all measurable randomized decision rules. -/
def finiteBayesUtility (P : I→Measure X) (f : J→I) (π : J→ℝ≥0) (u : J→A→ℝ) : ℝ :=
  (finiteMenuJoin (finiteActionPayoff P f (shiftedDecisionWeights π u)) univ).toReal
    - decisionUtilityShift u*(∑ i,(π i:ℝ))

theorem finiteDecisionUtility_le_Bayes (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)]
    (f : J→I) (π : J→ℝ≥0) (u : J→A→ℝ) (d : FiniteRandomizedDecision A X) :
    finiteDecisionUtility P f π u d≤finiteBayesUtility P f π u := by
  unfold finiteBayesUtility
  have he := randomized_finiteMenu_bound (finiteActionPayoff P f (shiftedDecisionWeights π u)) d
  have hr := ENNReal.toReal_mono
    (measure_ne_top (finiteMenuJoin (finiteActionPayoff P f (shiftedDecisionWeights π u))) univ) he
  rw [finiteDecisionUtility_shift] at hr
  linarith

theorem finiteBayesUtility_attained (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)]
    (f : J→I) (π : J→ℝ≥0) (u : J→A→ℝ) :
    ∃ d : FiniteDecisionRule A X, finiteDecisionUtility P f π u d.asRandomized
      =finiteBayesUtility P f π u := by
  let m := finiteActionPayoff P f (shiftedDecisionWeights π u)
  obtain ⟨d,hd⟩ := finiteMenuDecisionValue_attained m
  refine ⟨d,?_⟩
  have hr := congrArg ENNReal.toReal ((randomized_of_deterministic_score m d).trans hd)
  change (∑ a,(∫⁻ x,d.asRandomized.weight a x ∂finiteActionPayoff P f (shiftedDecisionWeights π u) a)).toReal
    = _ at hr
  rw [finiteDecisionUtility_shift] at hr
  unfold finiteBayesUtility
  linarith

theorem experimentLE_finiteBayes_mono (P : I→Measure X) (Q : I→Measure Y)
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
    (h : ExperimentLE P Q) (f : J→I) (π : J→ℝ≥0) (u : J→A→ℝ) :
    finiteBayesUtility P f π u≤finiteBayesUtility Q f π u := by
  unfold finiteBayesUtility
  exact sub_le_sub_right (ENNReal.toReal_mono (measure_ne_top _ _)
    (experimentLE_positiveMenu P Q h f (shiftedDecisionWeights π u))) _

#print axioms finiteBayesUtility_attained
#print axioms experimentLE_finiteBayes_mono
end ArbitraryRealUtilities

section LiteralExperimentTV
variable {X : Type*} [MeasurableSpace X]

/-- The manuscript's normalization, half the total variation of the actual
signed difference (not a distance on densities on a presumed reference). -/
def experimentTV (p q : Measure X) [IsFiniteMeasure p] [IsFiniteMeasure q] : ℝ :=
  ((p.toSignedMeasure-q.toSignedMeasure).totalVariation univ).toReal/2

theorem experimentTV_eq_overlapDistance (p q : Measure X) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    experimentTV p q=overlapDistance p q := by
  unfold experimentTV
  rw [SignedMeasure.totalVariation, Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart,Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top (p-q) _) (measure_ne_top (q-p) _),overlapDistance_eq_sub_mass]
  letI : IsFiniteMeasure (p⊓q) := isFiniteMeasure_of_le _ (show p⊓q≤p from inf_le_left)
  have hp := congrArg (fun μ : Measure X => (μ univ).toReal) (measure_sub_add_meet p q)
  have hq := congrArg (fun μ : Measure X => (μ univ).toReal) (measure_sub_add_meet q p)
  simp only [Measure.add_apply,measure_univ,ENNReal.toReal_one] at hp hq
  rw [ENNReal.toReal_add (measure_ne_top (p-q) _) (measure_ne_top (p⊓q) _)] at hp
  rw [show q⊓p=p⊓q from inf_comm q p,ENNReal.toReal_add (measure_ne_top (q-p) _) (measure_ne_top (p⊓q) _)] at hq
  linarith

#print axioms experimentTV_eq_overlapDistance
end LiteralExperimentTV

section PrintedExactInformationInterval
universe uAction uFiniteStates
variable {I X Y : Type*} [Nonempty I] [MeasurableSpace X] [MeasurableSpace Y]
attribute [local instance] intervalCubeBorel
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩
variable (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)]
local instance finalThresholdProbability (i : I) :
    IsProbabilityMeasure (thresholdExperiment P i) :=
  thresholdExperiment_probability P i

def TVPreservingRefinement (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (Q i)] : Prop :=
  ExperimentLE P Q ∧ ∀ i j,experimentTV (P i) (P j)=experimentTV (Q i) (Q j)

theorem threshold_is_TVPreservingRefinement : TVPreservingRefinement P (thresholdExperiment P) := by
  refine ⟨experimentLE_threshold P,?_⟩
  intro i j
  simpa only [experimentTV_eq_overlapDistance] using thresholdExperiment_pair_distance P i j

theorem exact_information_interval (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (Q i)] :
    TVPreservingRefinement P Q ↔ ExperimentLE P Q ∧ ExperimentLE Q (thresholdExperiment P) := by
  simp only [TVPreservingRefinement,experimentTV_eq_overlapDistance,information_interval_iff]

theorem threshold_maximizes_all_finite_decisions
    (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (Q i)] (h : TVPreservingRefinement P Q)
    {J : Type uFiniteStates} {A : Type uAction} [Fintype J] [Fintype A] [Nonempty A]
    (f : J→I) (π : J→ℝ≥0) (u : J→A→ℝ) :
    finiteBayesUtility Q f π u≤finiteBayesUtility (thresholdExperiment P) f π u :=
  experimentLE_finiteBayes_mono Q (thresholdExperiment P) ((exact_information_interval P Q).mp h).2 f π u

/-- Theorem 12.1.2 at the literal manuscript scope: the exact interval of
arbitrary measurable experiments, an actual greatest member, and the same
member attaining the upper Bayes value for all finite real-utility menus. -/
theorem printed_exact_information_interval (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (Q i)] :
    (TVPreservingRefinement P Q ↔ ExperimentLE P Q ∧ ExperimentLE Q (thresholdExperiment P)) ∧
    TVPreservingRefinement P (thresholdExperiment P) ∧
    (TVPreservingRefinement P Q →
      ∀ (J : Type uFiniteStates) (A : Type uAction) [Fintype J] [Fintype A] [Nonempty A]
        (f : J→I) (π : J→ℝ≥0) (u : J→A→ℝ),
        (∃ d : FiniteDecisionRule A (ThresholdCube I),
          finiteDecisionUtility (thresholdExperiment P) f π u d.asRandomized =
            finiteBayesUtility (thresholdExperiment P) f π u) ∧
        ∀ d : FiniteRandomizedDecision A Y,
          finiteDecisionUtility Q f π u d≤finiteBayesUtility (thresholdExperiment P) f π u) := by
  refine ⟨exact_information_interval P Q,threshold_is_TVPreservingRefinement P,?_⟩
  intro h J A _ _ _ f π u
  refine ⟨finiteBayesUtility_attained (thresholdExperiment P) f π u,?_⟩
  intro d
  exact (finiteDecisionUtility_le_Bayes Q f π u d).trans
    (threshold_maximizes_all_finite_decisions P Q h f π u)

/-- Any greatest refinement is informationally equivalent to the canonical
one. No antisymmetry assumption on the experiments is made. -/
theorem greatest_refinement_equivalent_to_threshold
    (G : I→Measure Y) [∀ i,IsProbabilityMeasure (G i)]
    (hG : TVPreservingRefinement P G)
    (hGreatest : ExperimentLE (thresholdExperiment P) G) :
    ExperimentLE G (thresholdExperiment P) ∧ ExperimentLE (thresholdExperiment P) G :=
  ⟨((exact_information_interval P G).mp hG).2,hGreatest⟩

#print axioms printed_exact_information_interval
#print axioms greatest_refinement_equivalent_to_threshold
end PrintedExactInformationInterval
end
end InvariantsAndUniversality.MeasureGeometry
