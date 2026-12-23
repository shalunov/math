
module
public import PrintedInformationInterval
import all PrintedInformationInterval
import all MetricDecoding
public import Mathlib.MeasureTheory.Measure.Comap
public import PrintedThresholdUpperChannel
import all PrintedThresholdUpperChannel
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

section CylinderPatterns
variable {I : Type*}
local instance patternCubeBorel : MeasurableSpace (ThresholdCube I) := borel _
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩

def cubeSignedMask (A N : Finset I) : Set (ThresholdCube I) :=
  cubeUpAll A ∩ ⋂ j∈N,(coordUp j)ᶜ

theorem cubeSignedMask_clopen (A N : Finset I) : IsClopen (cubeSignedMask A N) :=
  (cubeUpAll_clopen A).inter (isClopen_biInter_finset (fun j _=>(coordUp_clopen j).compl))

theorem cubeSignedMask_empty (A : Finset I) : cubeSignedMask A ∅=cubeUpAll A := by
  simp [cubeSignedMask]

theorem cubeSignedMask_exclude [DecidableEq I] (A N : Finset I) (j : I) :
    cubeSignedMask A (insert j N)=cubeSignedMask A N\coordUp j := by
  ext z
  simp only [cubeSignedMask,mem_inter_iff,mem_iInter,Finset.mem_insert,mem_compl_iff,Set.mem_sdiff]
  constructor
  · rintro ⟨ha,h⟩
    exact ⟨⟨ha,fun i hi=>h i (Or.inr hi)⟩,h j (Or.inl rfl)⟩
  · rintro ⟨⟨ha,hn⟩,hj⟩
    exact ⟨ha,fun i hi=>hi.elim (fun e=>e.symm ▸ hj) (hn i)⟩

theorem cubeSignedMask_include [DecidableEq I] (A N : Finset I) (j : I) :
    cubeSignedMask (insert j A) N=cubeSignedMask A N∩coordUp j := by
  rw [cubeSignedMask,cubeUpAll_insert,cubeSignedMask]
  ac_rfl

theorem cubeSignedMask_mass_eq_from_upward (m n : Measure (ThresholdCube I))
    [IsFiniteMeasure m] [IsFiniteMeasure n] (A N : Finset I) [DecidableEq I]
    (h : ∀ B : Finset I,A⊆B → B⊆A∪N → m (cubeUpAll B)=n (cubeUpAll B)) :
    m (cubeSignedMask A N)=n (cubeSignedMask A N) := by
  induction N using Finset.induction_on generalizing A with
  | empty => simpa only [cubeSignedMask_empty] using h A Finset.Subset.rfl (by simp)
  | @insert j N hj ih =>
    let U := cubeSignedMask A N
    let B := coordUp j
    have hU : m U=n U := ih A (fun F hA hN=>h F hA (hN.trans (by
      intro k hk
      exact Finset.mem_union.mpr ((Finset.mem_union.mp hk).imp id (fun hz=>Finset.mem_insert_of_mem hz)))))
    have hI : m (U∩B)=n (U∩B) := by
      change m (cubeSignedMask A N∩coordUp j)=n (cubeSignedMask A N∩coordUp j)
      rw [← cubeSignedMask_include]
      apply ih (insert j A)
      intro F hAF hFN
      apply h F ((Finset.subset_insert _ _).trans hAF)
      exact hFN.trans (by
        intro k hk
        simp only [Finset.mem_union,Finset.mem_insert] at hk ⊢
        tauto)
    have hm := measure_inter_add_sdiff (μ := m) U (coordUp_clopen j).1.measurableSet
    have hn := measure_inter_add_sdiff (μ := n) U (coordUp_clopen j).1.measurableSet
    rw [hI,hU,← hn] at hm
    rw [cubeSignedMask_exclude]
    exact le_antisymm (ENNReal.le_of_add_le_add_left (measure_ne_top n (U∩B)) hm.le)
      (ENNReal.le_of_add_le_add_left (measure_ne_top n (U∩B)) hm.ge)

#print axioms cubeSignedMask_mass_eq_from_upward
end CylinderPatterns

section PairFreeLayerCake
variable {I X : Type*} [MeasurableSpace X]
local instance measureLayerCubeBorel : MeasurableSpace (ThresholdCube I) := borel _

def stateJoinBottom (P : I→Measure X) (N : Finset I) : Measure X := N.sup P

theorem stateJoinBottom_le_finsetSum (P : I→Measure X) (N : Finset I) :
    stateJoinBottom P N≤∑ j∈N,P j :=
  Finset.sup_le (fun _j hj=>Finset.single_le_sum (fun _ _=>bot_le) hj)

instance stateJoinBottom_finite (P : I→Measure X) [∀ i,IsFiniteMeasure (P i)] (N : Finset I) :
    IsFiniteMeasure (stateJoinBottom P N) := isFiniteMeasure_of_le _ (stateJoinBottom_le_finsetSum P N)

def finiteJoinDensity (P : I→Measure X) (r : Measure X) (N : Finset I) (x : X) : ℝ≥0∞ :=
  N.sup (fun j=>(P j).rnDeriv r x)

theorem stateJoinBottom_withDensity (P : I→Measure X) [∀ i,IsFiniteMeasure (P i)]
    (r : Measure X) [IsFiniteMeasure r] (N : Finset I) (h : ∀ j∈N,P j≪r) :
    stateJoinBottom P N=r.withDensity (finiteJoinDensity P r N) := by
  let b := stateJoinBottom P N
  have hb : b≪r := (stateJoinBottom_le_finsetSum P N).absolutelyContinuous.trans (by
    classical
    induction N using Finset.induction_on with
    | empty => simp
    | @insert j N hj ih =>
      rw [Finset.sum_insert hj]
      exact (h j (Finset.mem_insert_self _ _)).add_left (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi))))
  apply le_antisymm
  · exact Finset.sup_le (fun j hj=>
      (Measure.withDensity_rnDeriv_eq _ _ (h j hj)).symm.le.trans (withDensity_mono
        (Eventually.of_forall fun x=>Finset.le_sup (f := fun i=>(P i).rnDeriv r x) hj)))
  · change r.withDensity (finiteJoinDensity P r N)≤b
    have hLE : ∀ᵐ x ∂r, ∀ j : N,(P j.val).rnDeriv r x≤b.rnDeriv r x :=
      ae_all_iff.mpr (fun j=>finite_rnDeriv_mono_of_ac (h j.val j.property) hb
        (Finset.le_sup j.property))
    rw [← Measure.withDensity_rnDeriv_eq _ _ hb]
    exact withDensity_mono (hLE.mono (fun x hx=>Finset.sup_le fun j hj=>hx ⟨j,hj⟩))

theorem finiteJoinDensity_measurable (P : I→Measure X) (r : Measure X) (N : Finset I) :
    Measurable (finiteJoinDensity P r N) := by
  classical
  induction N using Finset.induction_on with
  | empty => exact (measurable_const : Measurable (fun _ : X=>(0:ℝ≥0∞)))
  | @insert i N hi ih =>
    have he : finiteJoinDensity P r (insert i N)=fun x=>max ((P i).rnDeriv r x) (finiteJoinDensity P r N x) := by
      funext x
      exact Finset.sup_insert
    rw [he]
    exact (Measure.measurable_rnDeriv _ _).max ih

noncomputable def commonLayerDensity (P : I→Measure X) (r : Measure X) (i : I) (x : X) : ℝ≥0∞ :=
  min ((P i).rnDeriv r x) 1

theorem commonLayerDensity_measurable (P : I→Measure X) (r : Measure X) (i : I) :
    Measurable (commonLayerDensity P r i) :=
  (Measure.measurable_rnDeriv _ _).min measurable_const

theorem commonLayerDensity_ae (P : I→Measure X) [∀ i,IsFiniteMeasure (P i)]
    (r : Measure X) [IsFiniteMeasure r] {i : I} (h : P i≤r) :
    commonLayerDensity P r i=ᵐ[r] (P i).rnDeriv r := by
  have hm := finite_rnDeriv_mono_of_ac h.absolutelyContinuous Measure.AbsolutelyContinuous.rfl h
  filter_upwards [hm,Measure.rnDeriv_self r] with x hx hy
  exact min_eq_left (hx.trans_eq hy)

noncomputable def commonLayerMark (P : I→Measure X) (r : Measure X) (z : X×ℝ) : ThresholdCube I :=
  fun i=>decide (z.2<(commonLayerDensity P r i z.1).toReal)

theorem commonLayerMark_measurable (P : I→Measure X) (r : Measure X) (i : I) :
    MeasurableSet (commonLayerMark P r ⁻¹' coordUp i) := by
  have he : commonLayerMark P r ⁻¹' coordUp i =
    {z : X×ℝ | z.2<(commonLayerDensity P r i z.1).toReal} := by
    ext z
    simp [coordUp,commonLayerMark]
  rw [he]
  exact measurableSet_lt measurable_snd ((commonLayerDensity_measurable P r i).ennreal_toReal.comp measurable_fst)

noncomputable def commonLayerLaw (P : I→Measure X) (r : Measure X) [IsFiniteMeasure r] :
    Measure (ThresholdCube I) :=
  cubeReadingLaw (commonLayerMark P r) (commonLayerMark_measurable P r) (r.prod thresholdUniform)

instance commonLayerLaw_finite (P : I→Measure X) (r : Measure X) [IsFiniteMeasure r] :
    IsFiniteMeasure (commonLayerLaw P r) := cubeReadingLaw_finite _ _ _

theorem commonLayerProfile_gaps (P : I→Measure X) [∀ i,IsFiniteMeasure (P i)]
    (r : Measure X) [IsFiniteMeasure r] (A N : Finset I) (hA : A.Nonempty)
    (hAp : ∀ i∈A,P i≤r) (hNp : ∀ i∈N,P i≤r) :
    commonLayerLaw P r (cubeSignedMask A N) =
      (stateMeet P A hA-stateJoinBottom P N) univ := by
  classical
  let d (x : X) := A.inf' hA (fun j=>commonLayerDensity P r j x)
  let e (x : X) := N.sup (fun j=>commonLayerDensity P r j x)
  have hd (x : X) : d x≤1 := (Finset.inf'_le _ hA.choose_spec).trans (min_le_right _ _)
  have he (x : X) : e x≤1 := Finset.sup_le (fun a _=>min_le_right _ _)
  have hdt (x : X) : d x≠∞ := ne_of_lt ((hd x).trans_lt (by simp))
  have het (x : X) : e x≠∞ := ne_of_lt ((he x).trans_lt (by simp))
  have hCl := cubeSignedMask_clopen A N
  have hMark : MeasurableSet (commonLayerMark P r ⁻¹' cubeSignedMask A N) := by
    unfold cubeSignedMask cubeUpAll
    simp only [preimage_inter,preimage_iInter,preimage_compl]
    exact (A.measurableSet_biInter fun j _=>commonLayerMark_measurable P r j).inter
      (N.measurableSet_biInter fun j _=>(commonLayerMark_measurable P r j).compl)
  unfold commonLayerLaw
  rw [cubeReadingLaw_clopen _ _ _ _ hCl,Measure.prod_apply hMark]
  have hSlice (x : X) : thresholdUniform
      (Prod.mk x ⁻¹' (commonLayerMark P r ⁻¹' cubeSignedMask A N))=d x-e x := by
    let C (j : I) := commonLayerDensity P r j x
    have hCt (j) : C j≠∞ := ne_of_lt ((min_le_right _ 1).trans_lt (by simp))
    have hD (s : ℝ) : (∀ j∈A,s<(C j).toReal) ↔ s<(d x).toReal := by
      constructor
      · intro h
        obtain ⟨j,hj,heq⟩ := Finset.exists_mem_eq_inf' hA C
        exact (h j hj).trans_eq (congrArg ENNReal.toReal heq.symm)
      · intro h j hj
        exact h.trans_le (ENNReal.toReal_mono (hCt j) (Finset.inf'_le _ hj))
    have hE (s : ℝ) (hs : 0≤s) : (∀ j∈N,(C j).toReal≤s) ↔ (e x).toReal≤s := by
      constructor
      · intro h
        have hee : e x≤ENNReal.ofReal s := Finset.sup_le (fun j hj=>by
          change C j≤ENNReal.ofReal s
          rw [← ENNReal.ofReal_toReal (hCt j)]
          exact ENNReal.ofReal_le_ofReal (h j hj))
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hee).trans_eq (ENNReal.toReal_ofReal hs)
      · intro h j hj
        exact (ENNReal.toReal_mono (het x) (Finset.le_sup (f := C) hj)).trans h
    have hdb : (d x).toReal≤1 := by simpa using ENNReal.toReal_mono (show (1:ℝ≥0∞)≠∞ by simp) (hd x)
    have hRaw : (Prod.mk x ⁻¹' (commonLayerMark P r ⁻¹' cubeSignedMask A N))∩Ico (0:ℝ) 1
        =Ico (e x).toReal (d x).toReal := by
      ext s
      simp only [mem_preimage,cubeSignedMask,cubeUpAll,coordUp,mem_inter_iff,mem_iInter,
        mem_compl_iff,commonLayerMark,mem_ofPred_eq,decide_eq_true_eq,not_lt,mem_Ico]
      change ((∀ j∈A,s<(C j).toReal) ∧ (∀ j∈N,(C j).toReal≤s)) ∧ (0≤s ∧ s<1) ↔ _
      constructor
      · rintro ⟨⟨ha,hn⟩,⟨hs,h₁⟩⟩
        exact ⟨(hE s hs).mp hn,(hD s).mp ha⟩
      · rintro ⟨hl,hu⟩
        have hs := (ENNReal.toReal_nonneg (a := e x)).trans hl
        exact ⟨⟨(hD s).mpr hu,(hE s hs).mpr hl⟩,⟨hs,hu.trans_le hdb⟩⟩
    rw [thresholdUniform,Measure.restrict_apply (hMark.preimage
      (show Measurable (Prod.mk x : ℝ→X×ℝ) from measurable_const.prodMk measurable_id)),hRaw,Real.volume_Ico,
      ENNReal.ofReal_sub (d x).toReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hdt x),ENNReal.ofReal_toReal (het x)]
  simp_rw [hSlice]
  have hf : d =ᵐ[r] finiteDensityMeet r P A hA := by
    have h0 : ∀ᵐ x ∂r, ∀ j : A,commonLayerDensity P r j.val x=(P j.val).rnDeriv r x :=
      ae_all_iff.mpr (fun j=>commonLayerDensity_ae P r (hAp j.val j.property))
    exact h0.mono (fun x hx=>by
      apply le_antisymm <;> apply (Finset.le_inf'_iff hA _).mpr <;> intro j hj
      · exact (Finset.inf'_le _ hj).trans_eq (hx ⟨j,hj⟩)
      · exact (Finset.inf'_le _ hj).trans_eq (hx ⟨j,hj⟩).symm)
  have hg : e =ᵐ[r] finiteJoinDensity P r N := by
    have h0 : ∀ᵐ x ∂r, ∀ j : N,commonLayerDensity P r j.val x=(P j.val).rnDeriv r x :=
      ae_all_iff.mpr (fun j=>commonLayerDensity_ae P r (hNp j.val j.property))
    exact h0.mono (fun x hx=>by
      apply le_antisymm <;> apply Finset.sup_le <;> intro j hj
      · exact (hx ⟨j,hj⟩).le.trans (Finset.le_sup (f := fun k=>(P k).rnDeriv r x) hj)
      · exact (hx ⟨j,hj⟩).symm.le.trans (Finset.le_sup (f := fun k=>commonLayerDensity P r k x) hj))
  rw [lintegral_congr_ae ((hf.and hg).mono (fun x h=>by rw [h.1,h.2]))]
  have hJ := stateJoinBottom_withDensity P r N (fun j hj=>(hNp j hj).absolutelyContinuous)
  letI : IsFiniteMeasure (r.withDensity (finiteJoinDensity P r N)) := hJ ▸ inferInstance
  change (∫⁻ x,(finiteDensityMeet r P A hA-finiteJoinDensity P r N) x ∂r)=_
  calc
    _ = (r.withDensity (finiteDensityMeet r P A hA-finiteJoinDensity P r N)) univ := by
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    _ = _ := by
      rw [Measure.withDensity_sub (finiteDensityMeet_measurable r P A hA)
        (finiteJoinDensity_measurable P r N),
        ← stateMeet_withDensity r P A hA (fun j hj=>(hAp j hj).absolutelyContinuous),← hJ]

#print axioms commonLayerProfile_gaps
end PairFreeLayerCake

section LiteralMaskMasses
variable {I X : Type*} [MeasurableSpace X]
local instance literalMaskCubeBorel : MeasurableSpace (ThresholdCube I) := borel _
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩
variable (P : I→Measure X) [∀ i,IsFiniteMeasure (P i)]

def thresholdPattern (F A : Finset I) [DecidableEq I] : Set (ThresholdCube I) :=
  cubeSignedMask A (F\A)

def thresholdPatternWeight (F A : Finset I) [DecidableEq I] (hA : A.Nonempty) : ℝ≥0∞ :=
  (stateMeet P A hA-stateJoinBottom P (F\A)) univ

theorem thresholdPattern_clopen (F A : Finset I) [DecidableEq I] : IsClopen (thresholdPattern F A : Set (ThresholdCube I)) :=
  cubeSignedMask_clopen _ _

theorem thresholdPatternWeight_eq_state (F A : Finset I) [DecidableEq I] (hAF : A⊆F)
    {i : I} (hi : i∈A) :
    thresholdExperiment P i (thresholdPattern F A)=thresholdPatternWeight P F A ⟨i,hi⟩ := by
  let r := finiteProfileReference P F
  have hDom (j) (hj : j∈F) : P j≤r := finiteProfileReference_dominates P F hj
  have hEq : thresholdExperiment P i (cubeSignedMask A (F\A))=commonLayerLaw P r (cubeSignedMask A (F\A)) := by
    apply cubeSignedMask_mass_eq_from_upward
    intro B hAB hBF
    have hBi : i∈B := hAB hi
    have hBF' : B⊆F := hBF.trans (by
      intro j hj
      rcases Finset.mem_union.mp hj with hj|hj
      · exact hAF hj
      · exact (Finset.mem_sdiff.mp hj).1)
    unfold thresholdExperiment
    rw [thresholdSublaw_upAll P B hBi MeasurableSet.univ]
    have he := commonLayerProfile_gaps P r B ∅ ⟨i,hBi⟩ (fun j hj=>hDom j (hBF' hj)) (by simp)
    rw [cubeSignedMask_empty] at he
    exact (he.trans (by
      rw [stateJoinBottom,Finset.sup_empty]
      change (stateMeet P B ⟨i,hBi⟩-0) univ=_
      simp)).symm
  exact hEq.trans (commonLayerProfile_gaps P r A (F\A) ⟨i,hi⟩
    (fun j hj=>hDom j (hAF hj)) (fun j hj=>hDom j (Finset.mem_sdiff.mp hj).1))

theorem thresholdPattern_restrict_common (F A : Finset I) [DecidableEq I]
    {i j : I} (hi : i∈A) (hj : j∈A) :
    (thresholdExperiment P i).restrict (thresholdPattern F A)=
      (thresholdExperiment P j).restrict (thresholdPattern F A) := by
  apply thresholdSublaw_agreeOn P i j (thresholdPattern_clopen F A).1.measurableSet
  · intro z hz
    exact mem_iInter.mp (mem_iInter.mp hz.1 i) hi
  · intro z hz
    exact mem_iInter.mp (mem_iInter.mp hz.1 j) hj
  · exact MeasurableSet.univ

theorem thresholdPattern_restrict_zero (F A : Finset I) [DecidableEq I] {i : I}
    (hi : i∈F) (hn : i∉A) :
    (thresholdExperiment P i).restrict (thresholdPattern F A)=0 := by
  have hC := (thresholdPattern_clopen F A).1.measurableSet
  have hDom : (thresholdPattern F A : Set (ThresholdCube I))⊆(coordUp i)ᶜ := by
    intro z hz
    exact mem_iInter.mp (mem_iInter.mp hz.2 i) (Finset.mem_sdiff.mpr ⟨hi,hn⟩)
  have hOn : (thresholdExperiment P i).restrict (coordUp i)=thresholdExperiment P i :=
    thresholdSublaw_on_coord P i MeasurableSet.univ
  have hEmpty : (thresholdPattern F A : Set (ThresholdCube I))∩coordUp i=∅ := by
    apply disjoint_iff_inter_eq_empty.mp
    simpa only [compl_compl] using disjoint_compl_right_iff_subset.mpr hDom
  have hEq : ((thresholdExperiment P i).restrict (coordUp i)).restrict (thresholdPattern F A)=0 := by
    rw [Measure.restrict_restrict hC,hEmpty,Measure.restrict_empty]
  rwa [hOn] at hEq

#print axioms thresholdPatternWeight_eq_state
end LiteralMaskMasses

section PatternPartitionAndPrice
variable {I X Act : Type*} [MeasurableSpace X] [Fintype Act] [Nonempty Act]
local instance riskCubeBorel : MeasurableSpace (ThresholdCube I) := borel _
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩

variable [DecidableEq I]

abbrev ThresholdMasks (F : Finset I) := {A : Finset I // A∈F.powerset}

theorem thresholdPattern_mem_iff {F : Finset I} (A : ThresholdMasks F) (z : ThresholdCube I) :
    z∈thresholdPattern F A.val ↔ F.filter (fun j=>z j=true)=A.val := by
  have hSub : A.val⊆F := Finset.mem_powerset.mp A.property
  simp only [thresholdPattern,cubeSignedMask,cubeUpAll,coordUp,mem_inter_iff,mem_iInter,mem_compl_iff,
    mem_ofPred_eq,Finset.mem_sdiff]
  constructor
  · rintro ⟨ha,hb⟩
    ext i
    rw [Finset.mem_filter]
    exact ⟨fun hi=>by by_contra! h; exact hb i ⟨hi.1,h⟩ hi.2,fun hi=>⟨hSub hi,ha i hi⟩⟩
  · intro h
    refine ⟨fun i hi=>?_,fun i hi hn=>?_⟩
    · have he : i∈F.filter (fun j=>z j=true) := h.symm ▸ hi
      exact (Finset.mem_filter.mp he).2
    · exact hi.2 (h ▸ Finset.mem_filter.mpr ⟨hi.1,hn⟩)

theorem thresholdPattern_covers (F : Finset I) :
    (⋃ A : ThresholdMasks F,thresholdPattern F A.val : Set (ThresholdCube I))=univ := by
  ext z
  simp only [mem_iUnion,mem_univ,iff_true]
  exact ⟨⟨F.filter (fun j=>z j=true),Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩,
    (thresholdPattern_mem_iff _ _).mpr rfl⟩

theorem thresholdPattern_disjoint (F : Finset I) :
    Pairwise (Disjoint on fun A : ThresholdMasks F => (thresholdPattern F A.val : Set (ThresholdCube I))) := by
  intro A B hAB
  apply Set.disjoint_left.mpr
  intro z ha hb
  exact hAB (Subtype.ext (((thresholdPattern_mem_iff A z).mp ha).symm.trans
    ((thresholdPattern_mem_iff B z).mp hb)))

theorem thresholdPattern_sum_mass (F : Finset I) (ν : Measure (ThresholdCube I)) :
    ∑ A : ThresholdMasks F,ν (thresholdPattern F A.val)=ν univ := by
  have h := measure_iUnion (μ := ν) (thresholdPattern_disjoint F)
    (fun A : ThresholdMasks F=>(thresholdPattern_clopen F A.val).1.measurableSet)
  rwa [tsum_fintype,thresholdPattern_covers,eq_comm] at h

variable (P : I→Measure X) [∀ i,IsFiniteMeasure (P i)]

noncomputable def maskCarrier (F : Finset I) (A : ThresholdMasks F) : Measure (ThresholdCube I) := by
  classical
  exact if h : A.val.Nonempty then (thresholdExperiment P h.choose).restrict (thresholdPattern F A.val) else 0

theorem thresholdPattern_exact_carrier (F : Finset I) (A : ThresholdMasks F) (i : F) :
    (thresholdExperiment P i.val).restrict (thresholdPattern F A.val)=
      if i.val∈A.val then maskCarrier P F A else 0 := by
  by_cases hi:i.val∈A.val
  · have hA : A.val.Nonempty := ⟨i.val,hi⟩
    rw [ite_eq_left hi,maskCarrier,dite_eq_left hA]
    exact thresholdPattern_restrict_common P F A.val hi hA.choose_spec
  · rw [ite_eq_right hi]
    exact thresholdPattern_restrict_zero P F A.val i.property hi

theorem maskCarrier_mass (F : Finset I) (A : ThresholdMasks F) (hA : A.val.Nonempty) :
    maskCarrier P F A univ=thresholdPatternWeight P F A.val hA := by
  rw [maskCarrier,dite_eq_left hA,Measure.restrict_apply_univ]
  exact thresholdPatternWeight_eq_state P F A.val (Finset.mem_powerset.mp A.property) hA.choose_spec

instance maskCarrier_finite (F : Finset I) (A : ThresholdMasks F) :
    IsFiniteMeasure (maskCarrier P F A) := by
  classical
  unfold maskCarrier
  split <;> infer_instance

theorem finiteMenuJoin_restrict (m : Act→Measure X) (E : Set X) (hE : MeasurableSet E) :
    (finiteMenuJoin m).restrict E=finiteMenuJoin (fun a=>(m a).restrict E) := by
  let v := finiteMenuJoin (fun a=>(m a).restrict E)
  let w := finiteMenuJoin m
  apply le_antisymm
  · have hLe : w≤v+w.restrict Eᶜ := by
      apply finiteMenuJoin_le
      intro a
      rw [← Measure.restrict_add_restrict_compl (μ:=m a) hE]
      exact add_le_add (finiteMenu_le (fun a=>(m a).restrict E) a) (Measure.restrict_mono Subset.rfl (finiteMenu_le m a))
    have h := Measure.restrict_mono (Subset.rfl : E⊆E) hLe
    change w.restrict E ≤ (v+w.restrict Eᶜ).restrict E at h
    rw [Measure.restrict_add,Measure.restrict_restrict hE,inter_compl_self,Measure.restrict_empty,add_zero] at h
    exact h.trans Measure.restrict_le_self
  · exact finiteMenuJoin_le _ _ (fun a=>Measure.restrict_mono Subset.rfl (finiteMenu_le m a))

theorem measure_smul_comparison_nnreal {ν : Measure X} {a b : ℝ≥0} (h : a≤b) : a • ν≤b • ν := by
  intro s
  change (a:ℝ≥0∞)*ν s≤(b:ℝ≥0∞)*ν s
  gcongr

theorem finiteMenuJoin_scalar (c : Act→ℝ≥0) (ν : Measure X) :
    finiteMenuJoin (fun a=>c a • ν)=(Finset.univ.sup' Finset.univ_nonempty c) • ν := by
  apply le_antisymm
  · exact finiteMenuJoin_le _ _ (fun a=>measure_smul_comparison_nnreal
      (Finset.le_sup' c (Finset.mem_univ a)))
  · obtain ⟨a,ha,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty c
    rw [e]
    exact finiteMenu_le (fun a : Act=>c a • ν) a

def maskPayoffPositive {F : Finset I} (A : ThresholdMasks F)
    (w : F→Act→ℝ≥0) (a : Act) : ℝ≥0 := ∑ i : F,if i.val∈A.val then w i a else 0

theorem finiteActionPayoff_threshold_restrict (F : Finset I) (A : ThresholdMasks F)
    (w : F→Act→ℝ≥0) (a : Act) :
    (finiteActionPayoff (thresholdExperiment P) Subtype.val w a).restrict (thresholdPattern F A.val)=
      (maskPayoffPositive A w a) • maskCarrier P F A := by
  unfold finiteActionPayoff maskPayoffPositive
  rw [← Measure.sum_fintype,Measure.restrict_sum _ (thresholdPattern_clopen F A.val).1.measurableSet,
    Measure.sum_fintype,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.restrict_smul,thresholdPattern_exact_carrier P F A i]
  split <;> simp_all

theorem positiveThreshold_formula (F : Finset I) (w : F→Act→ℝ≥0) :
    (finiteMenuJoin (finiteActionPayoff (thresholdExperiment P) Subtype.val w) univ).toReal =
      ∑ A : ThresholdMasks F, ((↑(Finset.univ.sup' Finset.univ_nonempty (maskPayoffPositive A w))):ℝ)
        * (maskCarrier P F A univ).toReal := by
  let ν := finiteMenuJoin (finiteActionPayoff (thresholdExperiment P) Subtype.val w)
  let c (A : ThresholdMasks F) : ℝ≥0 := Finset.univ.sup' Finset.univ_nonempty (maskPayoffPositive A w)
  have he (A : ThresholdMasks F) : ν (thresholdPattern F A.val)=(c A:ℝ≥0∞)*maskCarrier P F A univ := by
    rw [← Measure.restrict_apply_univ]
    unfold ν
    rw [finiteMenuJoin_restrict _ _ (thresholdPattern_clopen F A.val).1.measurableSet]
    simp_rw [finiteActionPayoff_threshold_restrict P F A,finiteMenuJoin_scalar]
    rfl
  change (ν univ).toReal=_
  rw [← thresholdPattern_sum_mass F ν,ENNReal.toReal_sum (fun A _=>measure_ne_top ν _)]
  apply Finset.sum_congr rfl
  intro A _
  rw [he A,ENNReal.toReal_mul,ENNReal.coe_toReal]

#print axioms positiveThreshold_formula
end PatternPartitionAndPrice

section RealMaskPrice
variable {I X Act : Type*} [MeasurableSpace X] [Fintype Act] [Nonempty Act] [DecidableEq I]
local instance riskSignedCubeBorel : MeasurableSpace (ThresholdCube I) := borel _
variable (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)]

def expectedMaskPayoff {F : Finset I} (A : ThresholdMasks F)
    (π : F→ℝ≥0) (u : F→Act→ℝ) (a : Act) : ℝ :=
  ∑ i : F,if i.val∈A.val then (π i:ℝ)*u i a else 0

def expectedMaskPrior {F : Finset I} (A : ThresholdMasks F) (π : F→ℝ≥0) : ℝ :=
  ∑ i : F,if i.val∈A.val then (π i:ℝ) else 0

theorem shifted_maskPayoff_cast {F : Finset I} (A : ThresholdMasks F)
    (π : F→ℝ≥0) (u : F→Act→ℝ) (a : Act) :
    (maskPayoffPositive A (shiftedDecisionWeights π u) a:ℝ)
      =expectedMaskPayoff A π u a+decisionUtilityShift u*expectedMaskPrior A π := by
  unfold maskPayoffPositive expectedMaskPayoff expectedMaskPrior
  push_cast
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:i.val∈A.val
  · simp only [ite_eq_left hi,shiftedDecisionWeights,NNReal.coe_mul,
       Real.coe_toNNReal _ (decisionUtilityShift_nonnegative u i a)]
    ring
  · simp [hi]

theorem shifted_maskPayoff_max {F : Finset I} (A : ThresholdMasks F)
    (π : F→ℝ≥0) (u : F→Act→ℝ) :
    (↑(Finset.univ.sup' Finset.univ_nonempty (maskPayoffPositive A (shiftedDecisionWeights π u))):ℝ)
      =Finset.univ.sup' Finset.univ_nonempty (expectedMaskPayoff A π u)
          +decisionUtilityShift u*expectedMaskPrior A π := by
  obtain ⟨a,ha,ea⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (maskPayoffPositive A (shiftedDecisionWeights π u))
  obtain ⟨b,hb,eb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (expectedMaskPayoff A π u)
  apply le_antisymm
  · rw [ea,shifted_maskPayoff_cast A π u a]
    exact add_le_add (Finset.le_sup' (expectedMaskPayoff A π u) ha) le_rfl
  · rw [eb,← shifted_maskPayoff_cast A π u b]
    exact_mod_cast Finset.le_sup' (maskPayoffPositive A (shiftedDecisionWeights π u)) hb

theorem maskPrior_average (F : Finset I) (π : F→ℝ≥0) :
    ∑ A : ThresholdMasks F, expectedMaskPrior A π * (maskCarrier P F A univ).toReal =
      ∑ i : F,(π i:ℝ) := by
  unfold expectedMaskPrior
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have he (A : ThresholdMasks F) :
      (if i.val∈A.val then (π i:ℝ) else 0)*(maskCarrier P F A univ).toReal =
        (π i:ℝ)*(thresholdExperiment P i.val (thresholdPattern F A.val)).toReal := by
    have h := congrArg (fun ν : Measure (ThresholdCube I) => (ν univ).toReal)
      (thresholdPattern_exact_carrier P F A i)
    rw [Measure.restrict_apply_univ] at h
    by_cases hi:i.val∈A.val
    · rw [ite_eq_left hi] at h ⊢
      rw [h]
    · rw [ite_eq_right hi] at h ⊢
      rw [h]
      simp
  simp_rw [he]
  rw [← Finset.mul_sum,← ENNReal.toReal_sum (fun _ _=>measure_ne_top (thresholdExperiment P i.val) _),
    thresholdPattern_sum_mass]
  letI : Nonempty I := ⟨i.val⟩
  have ht : thresholdExperiment P i.val univ=1 := (thresholdExperiment_probability P i.val).measure_univ
  rw [ht,ENNReal.toReal_one,mul_one]

def literalThresholdRiskFormula (F : Finset I) (π : F→ℝ≥0) (u : F→Act→ℝ) : ℝ :=
  ∑ A : ThresholdMasks F, (if h : A.val.Nonempty then (thresholdPatternWeight P F A.val h).toReal else 0)
    * Finset.univ.sup' Finset.univ_nonempty (expectedMaskPayoff A π u)

theorem finiteBayesUtility_threshold_formula (F : Finset I) (π : F→ℝ≥0) (u : F→Act→ℝ) :
    finiteBayesUtility (thresholdExperiment P) Subtype.val π u=literalThresholdRiskFormula P F π u := by
  unfold finiteBayesUtility
  rw [positiveThreshold_formula P F]
  simp_rw [shifted_maskPayoff_max,add_mul,Finset.sum_add_distrib]
  have he : (∑ A : ThresholdMasks F, (decisionUtilityShift u*expectedMaskPrior A π)*(maskCarrier P F A univ).toReal)
      =decisionUtilityShift u*∑ i : F,(π i:ℝ) := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum,maskPrior_average]
  rw [he,add_sub_cancel_right]
  unfold literalThresholdRiskFormula
  apply Finset.sum_congr rfl
  intro A _
  by_cases h:A.val.Nonempty
  · rw [dite_eq_left h,maskCarrier_mass P F A h,mul_comm]
  · rw [dite_eq_right h,maskCarrier,dite_eq_right h]
    simp

#print axioms finiteBayesUtility_threshold_formula
end RealMaskPrice

section ObservableCoin
variable {X Y Z I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem coinEmbedding_left : MeasurableEmbedding (Sum.inl : X→X⊕Y) := by
  refine ⟨Sum.inl_injective,measurable_inl,fun s hS=>?_⟩
  apply measurableSet_sum_iff.mpr
  exact ⟨by rwa [preimage_image_eq _ Sum.inl_injective],by simp⟩

theorem coinEmbedding_right : MeasurableEmbedding (Sum.inr : Y→X⊕Y) := by
  refine ⟨Sum.inr_injective,measurable_inr,fun s hS=>?_⟩
  apply measurableSet_sum_iff.mpr
  exact ⟨by simp,by rwa [preimage_image_eq _ Sum.inr_injective]⟩

theorem coin_ranges_disjoint :
    Disjoint (range (Sum.inl : X→X⊕Y)) (range (Sum.inr : Y→X⊕Y)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  cases h

theorem coin_ranges_union :
    range (Sum.inl : X→X⊕Y)∪range (Sum.inr : Y→X⊕Y)=univ := by
  ext z
  cases z <;> simp

theorem comap_mono_of_embedding {f : X→Z} (hf : MeasurableEmbedding f) {μ ν : Measure Z} (h : μ≤ν) :
    μ.comap f≤ν.comap f := fun E=>by simp_rw [hf.comap_apply]; exact h _

theorem comap_finite_of_embedding {f : X→Z} (hf : MeasurableEmbedding f) (ν : Measure Z) [IsFiniteMeasure ν] :
    IsFiniteMeasure (ν.comap f) := by
  refine ⟨?_⟩
  rw [hf.comap_apply]
  exact measure_lt_top _ _

theorem comap_inf_of_embedding {f : X→Z} (hf : MeasurableEmbedding f) (μ ν : Measure Z) :
    (μ⊓ν).comap f=μ.comap f⊓ν.comap f := by
  apply le_antisymm
  · exact le_inf (comap_mono_of_embedding hf inf_le_left) (comap_mono_of_embedding hf inf_le_right)
  · let a := μ.comap f⊓ν.comap f
    have hmap : a.map f≤μ⊓ν := le_inf
      (((Measure.map_mono (show a≤μ.comap f from inf_le_left) hf.measurable).trans_eq (hf.map_comap μ)).trans
        Measure.restrict_le_self)
      (((Measure.map_mono (show a≤ν.comap f from inf_le_right) hf.measurable).trans_eq (hf.map_comap ν)).trans
        Measure.restrict_le_self)
    exact (hf.comap_map a).symm.le.trans (comap_mono_of_embedding hf hmap)

theorem comap_map_zero_of_disjoint_embeddings {f : X→Z} {g : Y→Z}
    (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    (hd : Disjoint (range f) (range g)) (ν : Measure Y) :
    (ν.map g).comap f=0 := by
  ext1 E hE
  rw [hf.comap_apply,Measure.map_apply hg.measurable (hf.measurableSet_image' hE)]
  have he : g ⁻¹' (f ''E)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨x,hx,h⟩
    exact disjoint_left.mp hd ⟨x,h⟩ ⟨y,rfl⟩
  simp [he]

theorem coin_decompose (ν : Measure (X⊕Y)) :
    ((ν.comap Sum.inl).map Sum.inl)+((ν.comap Sum.inr).map Sum.inr)=ν := by
  rw [coinEmbedding_left.map_comap,coinEmbedding_right.map_comap,← Measure.restrict_union coin_ranges_disjoint
    coinEmbedding_right.measurableSet_range,coin_ranges_union,Measure.restrict_univ]

theorem coin_measure_comap_mass (ν : Measure (X⊕Y)) :
    (ν.comap (Sum.inl : X→X⊕Y)) univ+(ν.comap (Sum.inr : Y→X⊕Y)) univ=ν univ := by
  have h := congrArg (fun μ : Measure (X⊕Y)=>μ univ) (coin_decompose ν)
  rw [Measure.add_apply,Measure.map_apply measurable_inl MeasurableSet.univ,
    Measure.map_apply measurable_inr MeasurableSet.univ,preimage_univ,preimage_univ] at h
  exact h

def observedCoinMeasure (t : ℝ≥0) (p : Measure X) (q : Measure Y) : Measure (X⊕Y) :=
  (1-t) • p.map Sum.inl+t • q.map Sum.inr

instance observedCoinMeasure_finite (t : ℝ≥0) (p : Measure X) (q : Measure Y)
    [IsFiniteMeasure p] [IsFiniteMeasure q] : IsFiniteMeasure (observedCoinMeasure t p q) := by
  unfold observedCoinMeasure
  infer_instance

theorem observedCoinMeasure_probability (t : ℝ≥0) (ht : t≤1) (p : Measure X) (q : Measure Y)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] : IsProbabilityMeasure (observedCoinMeasure t p q) := by
  refine ⟨?_⟩
  unfold observedCoinMeasure
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,Measure.map_apply measurable_inl MeasurableSet.univ,
    Measure.map_apply measurable_inr MeasurableSet.univ,preimage_univ,preimage_univ,measure_univ,measure_univ]
  change ((1-t:ℝ≥0):ℝ≥0∞)*1+(t:ℝ≥0∞)*1=1
  rw [mul_one,mul_one,← ENNReal.coe_add,tsub_add_cancel_of_le ht,ENNReal.coe_one]

theorem observedCoinMeasure_left (t : ℝ≥0) (p : Measure X) (q : Measure Y) :
    (observedCoinMeasure t p q).comap (Sum.inl : X→X⊕Y)=(1-t) • p := by
  rw [observedCoinMeasure,coinEmbedding_left.comap_add]
  change Measure.comap Sum.inl (((1-t:ℝ≥0):ℝ≥0∞) • p.map Sum.inl)+
    Measure.comap Sum.inl ((t:ℝ≥0∞) • q.map Sum.inr)=_
  rw [Measure.comap_smul,Measure.comap_smul,coinEmbedding_left.comap_map,
    comap_map_zero_of_disjoint_embeddings coinEmbedding_left coinEmbedding_right coin_ranges_disjoint,
    smul_zero,add_zero]
  rfl

theorem observedCoinMeasure_right (t : ℝ≥0) (p : Measure X) (q : Measure Y) :
    (observedCoinMeasure t p q).comap (Sum.inr : Y→X⊕Y)=t • q := by
  rw [observedCoinMeasure,coinEmbedding_right.comap_add]
  change Measure.comap Sum.inr (((1-t:ℝ≥0):ℝ≥0∞) • p.map Sum.inl)+
    Measure.comap Sum.inr ((t:ℝ≥0∞) • q.map Sum.inr)=_
  rw [Measure.comap_smul,Measure.comap_smul,coinEmbedding_right.comap_map,
    comap_map_zero_of_disjoint_embeddings coinEmbedding_right coinEmbedding_left coin_ranges_disjoint.symm,
    smul_zero,zero_add]
  rfl

theorem smul_measure_nnreal_inf (c : ℝ≥0) (a b : Measure X) : c • (a⊓b)=c • a⊓c • b := by
  have mono (k : ℝ≥0) : Monotone (fun ν : Measure X=>k • ν) := by
    intro x y h E
    change (k:ℝ≥0∞)*x E≤(k:ℝ≥0∞)*y E
    gcongr
  apply le_antisymm
  · exact le_inf (mono c inf_le_left) (mono c inf_le_right)
  · by_cases hc:c=0
    · simp [hc]
    · let q := c • a⊓c • b
      have hl : c⁻¹ • q≤a := by
        have h := mono c⁻¹ (show q≤c • a from inf_le_left)
        change c⁻¹ • q≤c⁻¹ • (c • a) at h
        rw [smul_smul,inv_mul_cancel₀ hc,one_smul] at h
        exact h
      have hr : c⁻¹ • q≤b := by
        have h := mono c⁻¹ (show q≤c • b from inf_le_right)
        change c⁻¹ • q≤c⁻¹ • (c • b) at h
        rw [smul_smul,inv_mul_cancel₀ hc,one_smul] at h
        exact h
      have he := mono c (le_inf hl hr)
      change c • (c⁻¹ • q)≤c • (a⊓b) at he
      rwa [smul_smul,mul_inv_cancel₀ hc,one_smul] at he

theorem observedCoinMeasure_inf (t : ℝ≥0) (p p' : Measure X) (q q' : Measure Y) :
    observedCoinMeasure t p q⊓observedCoinMeasure t p' q' = observedCoinMeasure t (p⊓p') (q⊓q') := by
  rw [← coin_decompose (observedCoinMeasure t p q⊓observedCoinMeasure t p' q')]
  rw [comap_inf_of_embedding coinEmbedding_left,comap_inf_of_embedding coinEmbedding_right]
  simp_rw [observedCoinMeasure_left,observedCoinMeasure_right,← smul_measure_nnreal_inf,
    Measure.map_smul _ measurable_inl.aemeasurable,Measure.map_smul _ measurable_inr.aemeasurable]
  rfl

theorem observedCoinMeasure_preserves_TV (t : ℝ≥0) (ht : t≤1)
    (p p' : Measure X) (q q' : Measure Y)
    [IsProbabilityMeasure p] [IsProbabilityMeasure p'] [IsProbabilityMeasure q] [IsProbabilityMeasure q']
    (hEq : experimentTV p p'=experimentTV q q') :
    experimentTV (observedCoinMeasure t p q) (observedCoinMeasure t p' q')=experimentTV p p' := by
  letI := observedCoinMeasure_probability t ht p q
  letI := observedCoinMeasure_probability t ht p' q'
  simp only [experimentTV_eq_overlapDistance] at hEq ⊢
  have hpr : (p⊓p') univ≠∞ := ne_top_of_le_ne_top (measure_ne_top p _) ((show p⊓p'≤p from inf_le_left) univ)
  have hqr : (q⊓q') univ≠∞ := ne_top_of_le_ne_top (measure_ne_top q _) ((show q⊓q'≤q from inf_le_left) univ)
  have hmeet : (q⊓q') univ=(p⊓p') univ := by
    apply (ENNReal.toReal_eq_toReal_iff' hqr hpr).mp
    simp only [overlapDistance,measure_univ,ENNReal.toReal_one] at hEq
    linarith
  simp only [overlapDistance,measure_univ,ENNReal.toReal_one]
  rw [observedCoinMeasure_inf,observedCoinMeasure,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.map_apply measurable_inl MeasurableSet.univ,Measure.map_apply measurable_inr MeasurableSet.univ,
    preimage_univ,preimage_univ,hmeet]
  change 1-((((1-t:ℝ≥0):ℝ≥0∞)*(p⊓p') univ)+(t:ℝ≥0∞)*(p⊓p') univ).toReal=_
  rw [← add_mul,← ENNReal.coe_add,tsub_add_cancel_of_le ht,ENNReal.coe_one,one_mul]

#print axioms observedCoinMeasure_preserves_TV
end ObservableCoin

section ObservableCoinArrow
variable {X Y Z I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable (P : I→Measure X) (Q : I→Measure Y)
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (Q i)]

def observedCoinExperiment (t : ℝ≥0) (i : I) : Measure (X⊕Y) :=
  observedCoinMeasure t (P i) (Q i)

instance observedCoinExperiment_finite (t : ℝ≥0) (i : I) :
    IsFiniteMeasure (observedCoinExperiment P Q t i) :=
  observedCoinMeasure_finite _ _ _

theorem comap_countably_generated {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {g : U→V} (hg : MeasurableEmbedding g)
    (A : I→Measure U) (B : I→Measure V) (h : ∀ i,(B i).comap g≪A i)
    {ν : Measure V} (hν : CountablyGeneratedAC B ν) :
    CountablyGeneratedAC A (ν.comap g) := by
  obtain ⟨J,hJ,hν⟩ := hν
  refine ⟨J,hJ,Measure.AbsolutelyContinuous.mk (fun E hE hz=>?_ )⟩
  rw [hg.comap_apply]
  apply hν
  rw [Measure.sum_apply _ (hg.measurableSet_image' hE)]
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  rw [← hg.comap_apply]
  exact h j.val ((Measure.le_sum (fun i : J=>A i.val) j).absolutelyContinuous hz)

theorem observedCoin_comap_left_mem (t : ℝ≥0) {ν : Measure (X⊕Y)}
    (hν : CountablyGeneratedAC (observedCoinExperiment P Q t) ν) :
    CountablyGeneratedAC P (ν.comap Sum.inl) := by
  apply comap_countably_generated coinEmbedding_left P (observedCoinExperiment P Q t) _ hν
  intro i
  rw [observedCoinExperiment,observedCoinMeasure_left]
  exact Measure.AbsolutelyContinuous.rfl.smul_left ((1-t:ℝ≥0):ℝ≥0∞)

theorem observedCoin_comap_right_mem (t : ℝ≥0) {ν : Measure (X⊕Y)}
    (hν : CountablyGeneratedAC (observedCoinExperiment P Q t) ν) :
    CountablyGeneratedAC Q (ν.comap Sum.inr) := by
  apply comap_countably_generated coinEmbedding_right Q (observedCoinExperiment P Q t) _ hν
  intro i
  rw [observedCoinExperiment,observedCoinMeasure_right]
  exact Measure.AbsolutelyContinuous.rfl.smul_left (t:ℝ≥0∞)

variable (R : I→Measure Z) [∀ i,IsFiniteMeasure (R i)]

noncomputable def observedCoinArrow (t : ℝ≥0) (A : PositiveBandArrow P R) (B : PositiveBandArrow Q R) :
    PositiveBandArrow (observedCoinExperiment P Q t) R := by
  letI (ν : Measure (X⊕Y)) [IsFiniteMeasure ν] : IsFiniteMeasure (ν.comap (Sum.inl : X→X⊕Y)) :=
    comap_finite_of_embedding coinEmbedding_left ν
  letI (ν : Measure (X⊕Y)) [IsFiniteMeasure ν] : IsFiniteMeasure (ν.comap (Sum.inr : Y→X⊕Y)) :=
    comap_finite_of_embedding coinEmbedding_right ν
  refine {
    map := fun ν _=>A.map (ν.comap Sum.inl)+B.map (ν.comap Sum.inr)
    finite := ?_
    mem := ?_
    add := ?_
    smul := ?_
  }
  · intro ν _ hν
    let := A.finite _ (observedCoin_comap_left_mem P Q t hν)
    let := B.finite _ (observedCoin_comap_right_mem P Q t hν)
    infer_instance
  · intro ν _ hν
    exact (A.mem _ (observedCoin_comap_left_mem P Q t hν)).add
      (B.mem _ (observedCoin_comap_right_mem P Q t hν))
  · intro μ ν _ _
    rw [A.map_congr_finite (coinEmbedding_left.comap_add μ ν),
      B.map_congr_finite (coinEmbedding_right.comap_add μ ν),A.add,B.add]
    ac_rfl
  · intro c ν _
    have hl : (c • ν).comap (Sum.inl : X→X⊕Y)=c • ν.comap Sum.inl :=
      Measure.comap_smul (c:ℝ≥0∞)
    have hr : (c • ν).comap (Sum.inr : Y→X⊕Y)=c • ν.comap Sum.inr :=
      Measure.comap_smul (c:ℝ≥0∞)
    rw [A.map_congr_finite hl,B.map_congr_finite hr,A.smul,B.smul,smul_add]

theorem observedCoinArrow_mass (t : ℝ≥0) (A : PositiveBandArrow P R) (B : PositiveBandArrow Q R)
    (hA : ∀ v [IsFiniteMeasure v],CountablyGeneratedAC P v→ A.map v univ=v univ)
    (hB : ∀ v [IsFiniteMeasure v],CountablyGeneratedAC Q v→ B.map v univ=v univ)
    (ν : Measure (X⊕Y)) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC (observedCoinExperiment P Q t) ν) :
    (observedCoinArrow P Q R t A B).map ν univ=ν univ := by
  letI : IsFiniteMeasure (ν.comap (Sum.inl : X→X⊕Y)) := comap_finite_of_embedding coinEmbedding_left ν
  letI : IsFiniteMeasure (ν.comap (Sum.inr : Y→X⊕Y)) := comap_finite_of_embedding coinEmbedding_right ν
  change (A.map (ν.comap Sum.inl)+B.map (ν.comap Sum.inr)) univ=_
  rw [Measure.add_apply,hA _ (observedCoin_comap_left_mem P Q t hν),
    hB _ (observedCoin_comap_right_mem P Q t hν),coin_measure_comap_mass]

theorem observedCoinArrow_row (t : ℝ≥0) (ht : t≤1) (A : PositiveBandArrow P R) (B : PositiveBandArrow Q R)
    (hA : ∀ i,A.map (P i)=R i) (hB : ∀ i,B.map (Q i)=R i) (i : I) :
    (observedCoinArrow P Q R t A B).map (observedCoinExperiment P Q t i)=R i := by
  let μ := observedCoinExperiment P Q t i
  letI : IsFiniteMeasure (μ.comap (Sum.inl : X→X⊕Y)) := comap_finite_of_embedding coinEmbedding_left μ
  letI : IsFiniteMeasure (μ.comap (Sum.inr : Y→X⊕Y)) := comap_finite_of_embedding coinEmbedding_right μ
  change A.map (μ.comap Sum.inl)+B.map (μ.comap Sum.inr)=_
  have hl : μ.comap (Sum.inl : X→X⊕Y)=(1-t) • P i := observedCoinMeasure_left t (P i) (Q i)
  have hr : μ.comap (Sum.inr : Y→X⊕Y)=t • Q i := observedCoinMeasure_right t (P i) (Q i)
  rw [A.map_congr_finite hl,B.map_congr_finite hr,A.smul,B.smul,hA,hB,← add_smul,
    tsub_add_cancel_of_le ht,one_smul]

theorem experimentLE_observedCoin (t : ℝ≥0) (ht : t≤1)
    (hP : ExperimentLE R P) (hQ : ExperimentLE R Q) :
    ExperimentLE R (observedCoinExperiment P Q t) := by
  obtain ⟨L,hL⟩ := hP
  obtain ⟨M,hM⟩ := hQ
  let A := signedBandArrow L hL.positive
  let B := signedBandArrow M hM.positive
  let D := observedCoinArrow P Q R t A B
  refine ⟨D.toSignedLinear,⟨D.toSignedLinear_positive,
    D.toSignedLinear_mass (observedCoinArrow_mass P Q R t A B (signedMassLeftInverse_arrow_mass L hL)
      (signedMassLeftInverse_arrow_mass M hM)),?_⟩⟩
  intro i
  let hGen := CountablyGeneratedAC.generator (observedCoinExperiment P Q t) i
  let := D.finite _ hGen
  exact (D.signedVal_positive _ hGen).trans (finite_signed_conversion_congr
    (observedCoinArrow_row P Q R t ht A B (signedMassLeftInverse_arrow_row L hL)
      (signedMassLeftInverse_arrow_row M hM) i))

#print axioms experimentLE_observedCoin
end ObservableCoinArrow

section ObservableCoinBayes
variable {A J I X Y : Type*} [Fintype A] [Nonempty A] [Fintype J] [MeasurableSpace X] [MeasurableSpace Y]

def FiniteRandomizedDecision.coinLeft (d : FiniteRandomizedDecision A (X⊕Y)) :
    FiniteRandomizedDecision A X where
  weight a x := d.weight a (Sum.inl x)
  measurable a := (d.measurable a).comp measurable_inl
  total x := d.total (Sum.inl x)

def FiniteRandomizedDecision.coinRight (d : FiniteRandomizedDecision A (X⊕Y)) :
    FiniteRandomizedDecision A Y where
  weight a y := d.weight a (Sum.inr y)
  measurable a := (d.measurable a).comp measurable_inr
  total y := d.total (Sum.inr y)

def FiniteRandomizedDecision.coinCombine (p : FiniteRandomizedDecision A X)
    (q : FiniteRandomizedDecision A Y) : FiniteRandomizedDecision A (X⊕Y) where
  weight a := Sum.elim (p.weight a) (q.weight a)
  measurable a := measurable_fun_sum (p.measurable a) (q.measurable a)
  total z := by cases z with | inl x => exact p.total x | inr y => exact q.total y

variable (P : I→Measure X) (Q : I→Measure Y)
variable [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]

theorem randomized_lintegral_coin (t : ℝ≥0) (ht : t≤1)
    (d : FiniteRandomizedDecision A (X⊕Y)) (a : A) (i : I) :
    (∫⁻ z,d.weight a z ∂observedCoinExperiment P Q t i).toReal =
      (1-(t:ℝ))*(∫⁻ x,d.coinLeft.weight a x ∂P i).toReal+
      (t:ℝ)*(∫⁻ y,d.coinRight.weight a y ∂Q i).toReal := by
  unfold observedCoinExperiment observedCoinMeasure
  rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_map (d.measurable a) measurable_inl,lintegral_map (d.measurable a) measurable_inr]
  change ((((1-t:ℝ≥0):ℝ≥0∞)*(∫⁻ x,d.coinLeft.weight a x ∂P i))+
      (t:ℝ≥0∞)*(∫⁻ y,d.coinRight.weight a y ∂Q i)).toReal=_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (randomized_lintegral_finite d.coinLeft _ a))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (randomized_lintegral_finite d.coinRight _ a)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.coe_toReal,NNReal.coe_sub ht,NNReal.coe_one]

theorem finiteDecisionUtility_observedCoin (t : ℝ≥0) (ht : t≤1)
    (f : J→I) (π : J→ℝ≥0) (u : J→A→ℝ) (d : FiniteRandomizedDecision A (X⊕Y)) :
    finiteDecisionUtility (observedCoinExperiment P Q t) f π u d =
      (1-(t:ℝ))*finiteDecisionUtility P f π u d.coinLeft+
      (t:ℝ)*finiteDecisionUtility Q f π u d.coinRight := by
  unfold finiteDecisionUtility
  simp_rw [randomized_lintegral_coin P Q t ht d,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_ <;> apply Finset.sum_congr rfl <;> intro a ha <;>
    apply Finset.sum_congr rfl <;> intro i hi <;> ring

theorem finiteBayesUtility_observedCoin (t : ℝ≥0) (ht : t≤1)
    (f : J→I) (π : J→ℝ≥0) (u : J→A→ℝ) :
    finiteBayesUtility (observedCoinExperiment P Q t) f π u=
      (1-(t:ℝ))*finiteBayesUtility P f π u+(t:ℝ)*finiteBayesUtility Q f π u := by
  letI (i : I) : IsProbabilityMeasure (observedCoinExperiment P Q t i) :=
    observedCoinMeasure_probability t ht _ _
  have ht' : 0≤1-(t:ℝ) := by exact sub_nonneg.mpr (by exact_mod_cast ht)
  have ht₀ : 0≤(t:ℝ) := t.property
  apply le_antisymm
  · obtain ⟨d,hd⟩ := finiteBayesUtility_attained (observedCoinExperiment P Q t) f π u
    rw [← hd,finiteDecisionUtility_observedCoin P Q t ht f π u]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (finiteDecisionUtility_le_Bayes P f π u d.asRandomized.coinLeft) ht')
      (mul_le_mul_of_nonneg_left (finiteDecisionUtility_le_Bayes Q f π u d.asRandomized.coinRight) ht₀)
  · obtain ⟨e,he⟩ := finiteBayesUtility_attained P f π u
    obtain ⟨d,hd⟩ := finiteBayesUtility_attained Q f π u
    rw [← he,← hd]
    have h := finiteDecisionUtility_le_Bayes (observedCoinExperiment P Q t) f π u
      (e.asRandomized.coinCombine d.asRandomized)
    rw [finiteDecisionUtility_observedCoin P Q t ht f π u] at h
    exact h

#print axioms finiteBayesUtility_observedCoin
end ObservableCoinBayes

section ExactSimultaneousFiniteRisks
variable {I X Y : Type*} [Nonempty I] [DecidableEq I] [MeasurableSpace X] [MeasurableSpace Y]
local instance simRiskCubeBorel : MeasurableSpace (ThresholdCube I) := borel _
variable (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)]

local instance finalRiskThresholdProbability (i : I) :
    IsProbabilityMeasure (thresholdExperiment P i) := thresholdExperiment_probability P i

abbrev CoinParameter := {t : ℝ≥0 // t≤1}

def thresholdObservedCoin (t : CoinParameter) : I→Measure (X⊕ThresholdCube I) :=
  observedCoinExperiment P (thresholdExperiment P) t.val

local instance thresholdObservedCoin_probability (t : CoinParameter) (i : I) :
    IsProbabilityMeasure (thresholdObservedCoin P t i) :=
  observedCoinMeasure_probability t.val t.property _ _

theorem thresholdObservedCoin_refines (t : CoinParameter) :
    TVPreservingRefinement P (thresholdObservedCoin P t) := by
  refine ⟨experimentLE_observedCoin P (thresholdExperiment P) P t.val t.property
    (experimentLE_refl P) (experimentLE_threshold P),?_⟩
  intro i j
  have h := (threshold_is_TVPreservingRefinement P).2 i j
  exact (observedCoinMeasure_preserves_TV t.val t.property _ _ _ _ h).symm

theorem sharp_exact_risk_extrema {A : Type*} [Fintype A] [Nonempty A]
    (F : Finset I) (π : F→ℝ≥0) (u : F→A→ℝ)
    (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (Q i)] (h : TVPreservingRefinement P Q) :
    finiteBayesUtility P Subtype.val π u≤finiteBayesUtility Q Subtype.val π u ∧
    finiteBayesUtility Q Subtype.val π u≤literalThresholdRiskFormula P F π u := by
  rw [← finiteBayesUtility_threshold_formula P F π u]
  exact ⟨experimentLE_finiteBayes_mono P Q h.1 Subtype.val π u,
    threshold_maximizes_all_finite_decisions P Q h Subtype.val π u⟩

theorem every_intermediate_risk_by_observed_coin {A : Type*} [Fintype A] [Nonempty A]
    (F : Finset I) (π : F→ℝ≥0) (u : F→A→ℝ)
    (v : ℝ) (h₀ : finiteBayesUtility P Subtype.val π u≤v) (h₁ : v≤literalThresholdRiskFormula P F π u) :
    ∃ t : CoinParameter,TVPreservingRefinement P (thresholdObservedCoin P t) ∧
      finiteBayesUtility (thresholdObservedCoin P t) Subtype.val π u=v := by
  rw [← finiteBayesUtility_threshold_formula P F π u] at h₁
  let L := finiteBayesUtility P Subtype.val π u
  let H := finiteBayesUtility (thresholdExperiment P) Subtype.val π u
  have h₀' : L≤v := h₀
  have h₁' : v≤H := h₁
  by_cases he : L=H
  · let t : CoinParameter := ⟨0,by simp⟩
    refine ⟨t,thresholdObservedCoin_refines P t,?_⟩
    unfold thresholdObservedCoin
    rw [finiteBayesUtility_observedCoin _ _ _ t.property]
    change (1-(0:ℝ))*L+0*H=v
    have h : v=L := le_antisymm (h₁'.trans_eq he.symm) h₀'
    simp [h]
  · have hgap : 0<H-L := sub_pos.mpr (lt_of_le_of_ne (h₀'.trans h₁') he)
    let r : ℝ := (v-L)/(H-L)
    have hr₀ : 0≤r := div_nonneg (sub_nonneg.mpr h₀') hgap.le
    have hr₁ : r≤1 := (div_le_iff₀ hgap).mpr (by linarith)
    let t : CoinParameter := ⟨r.toNNReal,by
      exact_mod_cast ((Real.coe_toNNReal r hr₀).trans_le hr₁)⟩
    refine ⟨t,thresholdObservedCoin_refines P t,?_⟩
    unfold thresholdObservedCoin
    rw [finiteBayesUtility_observedCoin _ _ _ t.property]
    change (1-(r.toNNReal:ℝ))*L+(r.toNNReal:ℝ)*H=v
    rw [Real.coe_toNNReal r hr₀]
    unfold r
    field_simp [hgap.ne']
    ring

/-- Corollary 12.1.3 for arbitrary measurable experiments: the same original
and threshold experiments give all lower/upper endpoints simultaneously;
each intermediate utility is realized by an actual observed coin experiment
preserving all state-pair distances. -/
theorem printed_sharp_simultaneous_finite_risks {A : Type*} [Fintype A] [Nonempty A]
    (F : Finset I) (π : F→ℝ≥0) (u : F→A→ℝ)
    (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (Q i)] :
    TVPreservingRefinement P P ∧ TVPreservingRefinement P (thresholdExperiment P) ∧
    finiteBayesUtility (thresholdExperiment P) Subtype.val π u=literalThresholdRiskFormula P F π u ∧
    (TVPreservingRefinement P Q →
      finiteBayesUtility P Subtype.val π u≤finiteBayesUtility Q Subtype.val π u ∧
      finiteBayesUtility Q Subtype.val π u≤literalThresholdRiskFormula P F π u) ∧
    (∀ v : ℝ, finiteBayesUtility P Subtype.val π u≤v → v≤literalThresholdRiskFormula P F π u →
      ∃ t : CoinParameter,TVPreservingRefinement P (thresholdObservedCoin P t) ∧
        finiteBayesUtility (thresholdObservedCoin P t) Subtype.val π u=v) :=
  ⟨⟨experimentLE_refl P,fun _ _=>rfl⟩,threshold_is_TVPreservingRefinement P,
    finiteBayesUtility_threshold_formula P F π u,sharp_exact_risk_extrema P F π u Q,
    every_intermediate_risk_by_observed_coin P F π u⟩


theorem probability_eq_of_experimentTV_zero {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (h : experimentTV p q=0) : p=q := by
  rw [experimentTV_eq_overlapDistance,overlapDistance,measure_univ,ENNReal.toReal_one] at h
  letI : IsFiniteMeasure (p⊓q) := isFiniteMeasure_of_le _ (show p⊓q≤p from inf_le_left)
  have hReal : ((p⊓q) univ).toReal=1 := by linarith
  have hMass : (p⊓q) univ=1 := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp (by simpa using hReal)
  have hp : p⊓q=p := Measure.eq_of_le_of_measure_univ_eq inf_le_left (hMass.trans (measure_univ : p univ=1).symm)
  have hq : p⊓q=q := Measure.eq_of_le_of_measure_univ_eq inf_le_right (hMass.trans (measure_univ : q univ=1).symm)
  exact hp.symm.trans hq

theorem experimentTV_preserving_injective (hP : Injective P)
    (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (Q i)]
    (h : ∀ i j,experimentTV (P i) (P j)=experimentTV (Q i) (Q j)) :
    Injective Q := by
  intro i j hij
  apply hP
  apply probability_eq_of_experimentTV_zero
  rw [h i j,experimentTV_eq_overlapDistance,hij,overlapDistance,inf_idem,sub_self]

theorem exact_unmarked_full_branching_risks
    {B : Type*} [MeasurableSpace B] {p : X→B} (hp : Measurable p) (μ : Measure B) [IsFiniteMeasure μ]
    (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (Q i)] (hP : ∀ i,(P i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) {R : ℕ→Set B}
    (hRank : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) (hTwo : μ (R 2)ᶜ=0)
    (hDist : ∀ i j,experimentTV (Q i) (Q j)=experimentTV (P i) (P j))
    {A : Type*} [Fintype A] [Nonempty A] (F : Finset I) (π : F→ℝ≥0) (u : F→A→ℝ) :
    finiteBayesUtility P Subtype.val π u≤finiteBayesUtility Q Subtype.val π u ∧
    finiteBayesUtility Q Subtype.val π u≤literalThresholdRiskFormula P F π u := by
  have hd : ∀ i j,overlapDistance (Q i) (Q j)=overlapDistance (P i) (P j) := by
    simpa only [experimentTV_eq_overlapDistance] using hDist
  obtain ⟨D,_,_,_,_,_,hD,_⟩ := metricDecodingUnmarked.{_,_,_,_,0,0} P Q hp μ hP hFull hRank hTwo
    (fun i=>by rw [measure_univ,measure_univ]) hd
  exact sharp_exact_risk_extrema P F π u Q ⟨⟨D.toSignedLinear,hD⟩,fun i j=>(hDist i j).symm⟩

#print axioms printed_sharp_simultaneous_finite_risks
#print axioms exact_unmarked_full_branching_risks
end ExactSimultaneousFiniteRisks
end
end InvariantsAndUniversality.MeasureGeometry
