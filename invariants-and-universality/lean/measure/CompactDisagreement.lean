
module
public import NarrowCutAndTrace
import all NarrowCutAndTrace
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import all MinimaxRecovery
public import AdditionalMomentConstraints
import all AdditionalMomentConstraints
import all PurificationGeometry
import all PurificationSequences
public section
open MeasureTheory Set Filter Function Topology TopologicalSpace
open InvariantsAndUniversality.MeasureExtensions InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators Topology symmDiff
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000

section CompactActualDisagreement
variable {S X Y : Type*}
variable [TopologicalSpace S] [T2Space S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (P : Y→ActualNarrowRadonLaw S) (p : C(S,X))
variable (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
variable (hP : ∀ i,((actualNarrowFamily P) i).map p=μ) (hFull : GeneratedCompleteLiftFamily (actualNarrowFamily P) p μ)

include hP hFull in
theorem actual_compact_extreme_max_cut (hC : IsCompact (range P))
    (i₀ : Y) (A : Set X) (hA : MeasurableSet A) (f : C(S,ℝ)) :
    ∃ e : TraceLiftIndex (actualNarrowFamily P) p, ∀ i,
      (∫ x in p⁻¹' A, f x ∂(actualNarrowFamily P) i)≤∫ x in p⁻¹' A, f x ∂(actualNarrowFamily P) e.1 := by
  classical
  let F := range P
  letI : CompactSpace F := isCompact_iff_compactSpace.mp hC
  let hCut (z : F) : ℝ := ∫ x in p⁻¹' A, f x ∂z.1.law
  have hc : Continuous hCut := by
    exact continuousOn_iff_continuous_domRestrict.mp
      (narrow_weighted_cut_read_continuous p μ F (fun a ⟨i,hi⟩ =>
        (congrArg (fun z : ActualNarrowRadonLaw S => z.law.map p) hi) ▸ (hP i).le) A hA f)
  let H (a b c : F) := a.1.law+b.1.law=c.1.law+c.1.law
  have hLin {a b c} (h : H a b c) : hCut a+hCut b=hCut c+hCut c := by
    have hAc := p.continuous.measurable hA
    let g := (p⁻¹' A).indicator (fun x => f x)
    have hI (z : F) : Integrable g z.1.law :=
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator hAc
    have h' := congrArg (fun m : Measure S => ∫ x, g x ∂m) h
    change (∫ x, g x ∂(a.1.law+b.1.law))=(∫ x, g x ∂(c.1.law+c.1.law)) at h'
    rw [integral_add_measure (hI a) (hI b),integral_add_measure (hI c) (hI c)] at h'
    simp_rw [g,integral_indicator hAc] at h'
    exact h'
  obtain ⟨a,_,hMax,hEx⟩ := compact_affine_max_midpoint_extreme (univ : Set F) isCompact_univ
    ⟨⟨P i₀,mem_range_self _⟩,mem_univ _⟩ (fun f a => actualNarrowRead a.1 f)
    (fun f => (actualNarrowRead_continuous f).comp continuous_subtype_val)
    (fun u _ v _ hv => Subtype.ext (actualNarrowRead_injective (funext hv)))
    H (fun {x y z} h f => integral_raw_midpoint x.1 y.1 z.1 h f) hCut hc hLin
  obtain ⟨i,hi⟩ := a.2
  have hMid : LiftRangeMidpointExtreme ((actualNarrowFamily P) i) (actualNarrowFamily P) := by
    refine ⟨mem_range_self _,?_⟩
    rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ h
    let u : F := ⟨P j,mem_range_self _⟩
    let v : F := ⟨P k,mem_range_self _⟩
    have hu : H u v a := by
      change (P j).law+(P k).law=a.1.law+a.1.law
      rw [← hi]
      exact h
    have he := hEx u (mem_univ _) v (mem_univ _) hu
    exact ⟨(congrArg (fun u : F => u.1.law) he.1).trans (congrArg ActualNarrowRadonLaw.law hi).symm,
      (congrArg (fun u : F => u.1.law) he.2).trans (congrArg ActualNarrowRadonLaw.law hi).symm⟩
  refine ⟨⟨i,(liftRangeMidpointExtreme_iff_trace p.continuous.measurable hP hFull i).mp hMid⟩,fun j => ?_⟩
  have he : hCut (⟨P j,mem_range_self _⟩ : F)≤hCut a := hMax (mem_univ _)
  change (∫ x in p⁻¹' A, f x ∂(actualNarrowFamily P) j)≤∫ x in p⁻¹' A, f x ∂a.1.law at he
  rwa [← hi] at he

theorem equal_lifts_on_base_larger_mod_null {a b : Measure S}
    (hA : a.map p=μ) (hB : b.map p=μ) {D E : Set X} (hD : MeasurableSet D)
    (hE : MeasurableSet E) (hDE : μ (E\D)=0)
    (he : a.restrict (p⁻¹'Eᶜ)=b.restrict (p⁻¹'Eᶜ)) :
    a.restrict (p⁻¹'Dᶜ)=b.restrict (p⁻¹'Dᶜ) := by
  have hDu (ν : Measure S) (hν : ν.map p=μ) :
      p⁻¹'Dᶜ =ᵐ[ν] (p⁻¹'Dᶜ)∩(p⁻¹'Eᶜ) := by
    have hZ : ν (p⁻¹'(E\D))=0 := by
      rw [← Measure.map_apply p.continuous.measurable (hE.diff hD),hν,hDE]
    have hAway : ∀ᵐ x ∂ν, x∉p⁻¹'(E\D) := ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hZ)
    exact hAway.mono fun x h => propext ⟨fun hx => ⟨hx,fun he => h ⟨he,hx⟩⟩,And.left⟩
  rw [Measure.restrict_congr_set (hDu a hA),Measure.restrict_congr_set (hDu b hB),
    ← Measure.restrict_restrict (p.continuous.measurable hD.compl),he,
    Measure.restrict_restrict (p.continuous.measurable hD.compl)]

theorem pasted_option_disjointed_partition (B : ℕ→Set X) (hB : ∀ n,MeasurableSet (B n)) :
    ∃ A : MeasureCellPartition (univ : Set X) (Option ℕ),
      A.cells none=(⋃ n,B n)ᶜ ∧ ∀ n,A.cells (some n)=disjointed B n := by
  let U := ⋃ n,B n
  let A : Option ℕ→Set X := fun o => o.elim Uᶜ (disjointed B)
  have hDis (n : ℕ) : Disjoint Uᶜ (disjointed B n) :=
    disjoint_left.mpr fun _ hx hy => hx (mem_iUnion.mpr ⟨n,disjointed_le B n hy⟩)
  refine ⟨⟨A,?_,?_,?_⟩,rfl,fun _ => rfl⟩
  · intro i
    cases i with
    | none => exact (MeasurableSet.iUnion hB).compl
    | some n => exact MeasurableSet.disjointed hB n
  · intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hDis _
    · exact (hDis _).symm
    · exact disjoint_disjointed B (by intro he; exact hij (congrArg some he))
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x∈U
    · obtain ⟨n,hn⟩ := mem_iUnion.mp (show x∈⋃ n,disjointed B n by rwa [iUnion_disjointed])
      exact mem_iUnion.mpr ⟨some n,hn⟩
    · exact mem_iUnion.mpr ⟨none,hx⟩

include hP hFull in
theorem compact_pair_covers_disagreement (hC : IsCompact (range P)) (i₀ : Y) :
    ∃ (D : Set X) (a b : TraceLiftIndex (actualNarrowFamily P) p), MeasurableSet D ∧
      ((actualNarrowFamily P) a.1).restrict (p⁻¹'D) ⟂ₘ ((actualNarrowFamily P) b.1).restrict (p⁻¹'D) ∧
      ∀ i j, ((actualNarrowFamily P) i).restrict (p⁻¹'Dᶜ)=((actualNarrowFamily P) j).restrict (p⁻¹'Dᶜ) := by
  classical
  obtain ⟨e₀,-⟩ := actual_compact_extreme_max_cut P p μ hP hFull hC i₀ univ MeasurableSet.univ 0
  let I := TraceLiftIndex (actualNarrowFamily P) p × TraceLiftIndex (actualNarrowFamily P) p
  choose B hB hAgree hSing using fun i : I =>
    deterministic_actual_disagreement p.continuous.measurable ((actualNarrowFamily P) i.1.1) ((actualNarrowFamily P) i.2.1) i.1.2 i.2.2
      (hP i.1.1) (hP i.2.1)
  obtain ⟨J,hJ,hCover⟩ := finiteMeasure_countable_essential_cover μ B hB
  obtain ⟨j,hj⟩ := countable_subset_sequence_cover hJ ((e₀,e₀) : I)
  let D := ⋃ n,B (j n)
  have hD : MeasurableSet D := MeasurableSet.iUnion (fun n => hB (j n))
  have hDmax (i : I) : μ (B i\D)=0 := by
    apply measure_mono_null _ (hCover i)
    apply sdiff_subset_sdiff_right
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    obtain ⟨n,hn⟩ := hj k.2
    exact mem_iUnion.mpr ⟨n,hn.symm ▸ hk⟩
  have hEqT (u v : TraceLiftIndex (actualNarrowFamily P) p) :
      ((actualNarrowFamily P) u.1).restrict (p⁻¹'Dᶜ)=((actualNarrowFamily P) v.1).restrict (p⁻¹'Dᶜ) :=
    equal_lifts_on_base_larger_mod_null p μ (hP u.1) (hP v.1) hD (hB (u,v))
      (hDmax (u,v)) (hAgree (u,v))
  obtain ⟨C,hNo,hSome⟩ := pasted_option_disjointed_partition (fun n => B (j n)) (fun n => hB (j n))
  let g (o : Option ℕ) := o.elim e₀ (fun n => (j n).1)
  let h (o : Option ℕ) := o.elim e₀ (fun n => (j n).2)
  obtain ⟨a,ha⟩ := tracePasting_partition_cuts p.continuous.measurable hP hFull C g e₀
  obtain ⟨b,hb⟩ := tracePasting_partition_cuts p.continuous.measurable hP hFull C h e₀
  have hCd : Pairwise (fun i j : ℕ => Disjoint (p⁻¹' C.cells (some i)) (p⁻¹' C.cells (some j))) :=
    fun i j hij => (C.disjoint (show (some i : Option ℕ)≠some j from fun he => hij (Option.some.inj he))).preimage _
  have hDu : (p⁻¹'D)=⋃ n,p⁻¹'C.cells (some n) := by
    rw [← preimage_iUnion]
    apply congrArg (fun E => p⁻¹'E)
    simp_rw [hSome]
    exact iUnion_disjointed.symm
  have hSplit (n m : ℕ) :
      ((actualNarrowFamily P) a.1).restrict (p⁻¹'C.cells (some n)) ⟂ₘ ((actualNarrowFamily P) b.1).restrict (p⁻¹'C.cells (some m)) := by
    by_cases hNM : n=m
    · subst m
      rw [ha,hb]
      change ((actualNarrowFamily P) (j n).1.1).restrict _ ⟂ₘ ((actualNarrowFamily P) (j n).2.1).restrict _
      have hIncl : p⁻¹' C.cells (some n)⊆p⁻¹' B (j n) := preimage_mono (by rw [hSome]; exact disjointed_le _ _)
      exact (hSing (j n)).mono (Measure.restrict_mono hIncl le_rfl) (Measure.restrict_mono hIncl le_rfl)
    · let E := p⁻¹' C.cells (some m)
      have hE : MeasurableSet E := p.continuous.measurable (C.measurable (some m))
      refine ⟨E,hE,?_,?_⟩
      · rw [Measure.restrict_apply hE,disjoint_iff_inter_eq_empty.mp (hCd hNM).symm,measure_empty]
      · rw [Measure.restrict_apply hE.compl,compl_inter_self,measure_empty]
  have hs : ((actualNarrowFamily P) a.1).restrict (p⁻¹'D) ⟂ₘ ((actualNarrowFamily P) b.1).restrict (p⁻¹'D) := by
    rw [hDu,Measure.restrict_iUnion hCd (fun n => p.continuous.measurable (C.measurable (some n))),
      Measure.restrict_iUnion hCd (fun n => p.continuous.measurable (C.measurable (some n)))]
    exact Measure.MutuallySingular.sum_left.mpr fun n => Measure.MutuallySingular.sum_right.mpr (hSplit n)
  refine ⟨D,a,b,hD,hs,fun i j => ?_⟩
  have he (i) : ((actualNarrowFamily P) i).restrict (p⁻¹'Dᶜ)=((actualNarrowFamily P) e₀.1).restrict (p⁻¹'Dᶜ) := by
    letI : ((actualNarrowFamily P) i).Regular := (P i).regular
    letI : (((actualNarrowFamily P) i).restrict (p⁻¹'Dᶜ)).Regular := inferInstance
    letI : ((actualNarrowFamily P) e₀.1).Regular := (P e₀.1).regular
    letI : (((actualNarrowFamily P) e₀.1).restrict (p⁻¹'Dᶜ)).Regular := inferInstance
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    obtain ⟨u,hu⟩ := actual_compact_extreme_max_cut P p μ hP hFull hC i₀ Dᶜ hD.compl f.toContinuousMap
    obtain ⟨v,hv⟩ := actual_compact_extreme_max_cut P p μ hP hFull hC i₀ Dᶜ hD.compl (-f.toContinuousMap)
    have hU := hu i
    have hV := hv i
    change (∫ x, f x ∂(((actualNarrowFamily P) i).restrict (p⁻¹'Dᶜ)))≤∫ x, f x ∂(((actualNarrowFamily P) u.1).restrict (p⁻¹'Dᶜ)) at hU
    change (∫ x, -f x ∂(((actualNarrowFamily P) i).restrict (p⁻¹'Dᶜ)))≤∫ x, -f x ∂(((actualNarrowFamily P) v.1).restrict (p⁻¹'Dᶜ)) at hV
    rw [hEqT u e₀] at hU
    rw [hEqT v e₀,integral_neg,integral_neg] at hV
    exact le_antisymm hU (neg_le_neg_iff.mp hV)
  exact (he i).trans (he j).symm

#print axioms compact_pair_covers_disagreement
end CompactActualDisagreement

end
end InvariantsAndUniversality.MeasureGeometry
