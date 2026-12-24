import IUCantorFiniteParentTapesStock
import Mathlib.MeasureTheory.Measure.Regular

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

theorem haarCylinderProbability_ac (n : ℕ) (a : Cantor) :
    haarCylinderProbability n a ≪ fairHaar := by
  intro B hB
  rw [haarCylinderProbability,Measure.smul_apply]
  have h : fairHaar.restrict (cantorPrefixObservations.cell n a) B=0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_le_self (μ:=fairHaar)
        (s:=cantorPrefixObservations.cell n a)) B |>.trans_eq hB)
  simp [h]

theorem haarCylinderProductProbability_formula (n : ℕ) (a b : Cantor) :
    (haarCylinderProbability n a).prod (haarCylinderProbability n b) =
      ((fairHaar.prod fairHaar) (cantorPairPrefixObservations.cell n (a,b)))⁻¹ •
        (fairHaar.prod fairHaar).restrict (cantorPairPrefixObservations.cell n (a,b)) := by
  rw [haarCylinderProbability,haarCylinderProbability,Measure.prod_smul_left,
    Measure.prod_smul_right,smul_smul,Measure.prod_restrict]
  simp only [cantorPairPrefixObservations_cell,cantorPrefixObservations_cell,Measure.prod_prod]
  rw [ENNReal.mul_inv] <;>
    first | exact Or.inl (measure_ne_top _ _) | exact Or.inl (haar_cylinder_ne_zero _ _)

theorem haarCylinderProductProbability_real (n : ℕ) (a b : Cantor) {B : Set (Cantor×Cantor)}
    (mB : MeasurableSet B) :
    ((haarCylinderProbability n a).prod (haarCylinderProbability n b)).real B =
      cantorPairPrefixObservations.density (fairHaar.prod fairHaar) B n (a,b) := by
  simp only [haarCylinderProductProbability_formula,PrefixObservations.density,
    measureReal_def,Measure.smul_apply,Measure.restrict_apply mB,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  rw [div_eq_inv_mul,inter_comm]

theorem haarCylinderProductProbability_ac (n : ℕ) (a b : Cantor) :
    (haarCylinderProbability n a).prod (haarCylinderProbability n b) ≪ (fairHaar.prod fairHaar) :=
  (haarCylinderProbability_ac n a).prod (haarCylinderProbability_ac n b)

theorem dyadicVerticalSection_measurable {F : Set (Cantor×Cantor)}
    (mF : MeasurableSet F) (a : Cantor) : MeasurableSet (dyadicVerticalSection F a) :=
  (measurable_const.prodMk measurable_id) mF

theorem dyadicVerticalSection_closed {F : Set (Cantor×Cantor)}
    (cF : IsClosed F) (a : Cantor) : IsClosed (dyadicVerticalSection F a) :=
  cF.preimage (continuous_const.prodMk continuous_id)

private theorem measure_eq_of_diff_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S T : Set X} (hST : S⊆T) (hS : MeasurableSet S)
    (hzero : μ (SDiff.sdiff T S)=0) : μ S=μ T := by
  rw [←measure_sdiff_add_inter (μ:=μ) T hS,hzero,zero_add,inter_eq_right.mpr hST]

theorem haar_joint_goodPair_tendsto {F : Set (Cantor×Cantor)} (mF : MeasurableSet F)
    (sF : SwapInvariant F) {a b : Cantor} (h : (a,b)∈goodDyadicPairs F) :
    Tendsto (fun n=>((haarCylinderProbability n a).prod (haarCylinderProbability n b)).real
      (goodDyadicPairs F)) atTop (𝓝 1) := by
  have he (n : ℕ) : ((haarCylinderProbability n a).prod (haarCylinderProbability n b)).real
      (goodDyadicPairs F) =
      cantorPairPrefixObservations.density (fairHaar.prod fairHaar) F n (a,b) := by
    rw [←haarCylinderProductProbability_real n a b mF,measureReal_def,measureReal_def]
    congr 1
    exact measure_eq_of_diff_zero (goodDyadicPairs_subset F) (goodDyadicPairs_measurable mF)
      (haarCylinderProductProbability_ac n a b (goodDyadicPairs_nullDiff mF sF))
  simpa only [he] using h.2.1

theorem haar_sectional_goodPair_tendsto {F : Set (Cantor×Cantor)} (mF : MeasurableSet F)
    (sF : SwapInvariant F) {a b : Cantor} (h : (a,b)∈goodDyadicPairs F)
    (hsec : fairHaar (dyadicVerticalSection (SDiff.sdiff F (goodDyadicPairs F)) a)=0) :
    Tendsto (fun n=>(haarCylinderProbability n b).real
      (dyadicVerticalSection (goodDyadicPairs F) a)) atTop (𝓝 1) := by
  have hSec : dyadicVerticalSection F a=dyadicHorizontalSection F a :=
    Set.ext fun x=>sF (a,x)
  have he (n : ℕ) : (haarCylinderProbability n b).real (dyadicVerticalSection (goodDyadicPairs F) a) =
      dyadicSectionDensity F n (b,a) := by
    change _ = cantorPrefixObservations.density fairHaar (dyadicHorizontalSection F a) n b
    rw [←hSec,←haarCylinderProbability_real n b (dyadicVerticalSection_measurable mF a),
      measureReal_def,measureReal_def]
    congr 1
    exact measure_eq_of_diff_zero (fun _ h=>goodDyadicPairs_subset F h)
      (dyadicVerticalSection_measurable (goodDyadicPairs_measurable mF) a)
      (haarCylinderProbability_ac n b hsec)
  have hh : Tendsto (fun n=>dyadicSectionDensity F n (b,a)) atTop (𝓝 1) := h.2.2.2
  simpa only [he] using hh

def goodPairBank (F : ℕ→Set (Cantor×Cantor)) : Set (Cantor×Cantor) :=
  ⋃ m, goodDyadicPairs (F m)

theorem goodPairBank_measurable (F : ℕ→Set (Cantor×Cantor)) (mF : ∀ m, MeasurableSet (F m)) :
    MeasurableSet (goodPairBank F) := MeasurableSet.iUnion fun m=>goodDyadicPairs_measurable (mF m)

theorem goodPairBank_swap (F : ℕ→Set (Cantor×Cantor))
    (mF : ∀ m, MeasurableSet (F m)) (sF : ∀ m, SwapInvariant (F m)) : SwapInvariant (goodPairBank F) := by
  intro p
  simp only [goodPairBank,mem_iUnion]
  exact exists_congr fun m=>goodDyadicPairs_symmetric (mF m) (sF m) p

theorem goodPairBank_ae (F : ℕ→Set (Cantor×Cantor)) (mF : ∀ m, MeasurableSet (F m))
    (sF : ∀ m, SwapInvariant (F m))
    (hF : ∀ᵐ p ∂fairHaar.prod fairHaar, p∈⋃ m, F m) :
    ∀ᵐ p ∂fairHaar.prod fairHaar, p∈goodPairBank F := by
  have h (m : ℕ) : ∀ᵐ p ∂fairHaar.prod fairHaar,
      p∈F m → p∈goodDyadicPairs (F m) :=
    (measure_eq_zero_iff_ae_notMem.mp (goodDyadicPairs_nullDiff (mF m) (sF m))).mono
      fun _ hp hF=>Classical.byContradiction fun hpP=>hp ⟨hF,hpP⟩
  filter_upwards [hF,eventually_countable_forall.mpr h] with p hp hP
  obtain ⟨m,hm⟩ := mem_iUnion.mp hp
  exact mem_iUnion.mpr ⟨m,hP m hm⟩

def GoodHaarAnchor (F : ℕ→Set (Cantor×Cantor)) (a : Cantor) : Prop :=
  (∀ᵐ b ∂fairHaar,(a,b)∈goodPairBank F) ∧
  (∀ m, fairHaar (dyadicVerticalSection (SDiff.sdiff (F m) (goodDyadicPairs (F m))) a)=0) ∧
  ∀ m, Tendsto (fun n=>∫ x,sectionVariation (F m) a x ∂haarCylinderProbability n a) atTop (𝓝 0)

theorem haar_goodAnchor_ae (F : ℕ→Set (Cantor×Cantor))
    (mF : ∀ m, MeasurableSet (F m)) (sF : ∀ m, SwapInvariant (F m))
    (hF : ∀ᵐ p ∂fairHaar.prod fairHaar,p∈⋃ m,F m) :
    ∀ᵐ a ∂fairHaar, GoodHaarAnchor F a := by
  have hRows := Measure.ae_ae_of_ae_prod (goodPairBank_ae F mF sF hF)
  have hn (m : ℕ) : ∀ᵐ a ∂fairHaar,
      fairHaar (dyadicVerticalSection (SDiff.sdiff (F m) (goodDyadicPairs (F m))) a)=0 :=
    (Measure.measure_prod_null ((mF m).diff (goodDyadicPairs_measurable (mF m)))).mp
      (goodDyadicPairs_nullDiff (mF m) (sF m))
  have hv (m : ℕ) : ∀ᵐ a ∂fairHaar,
      Tendsto (fun n=>∫ x,sectionVariation (F m) a x ∂haarCylinderProbability n a) atTop (𝓝 0) := by
    simpa only [haarCylinderProbability_integral] using haar_L1_section_variation_ae (mF m)
  filter_upwards [hRows,eventually_countable_forall.mpr hn,eventually_countable_forall.mpr hv] with a h1 h2 h3
  exact ⟨h1,h2,h3⟩


theorem dyadicBudget_tendsto : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)

theorem haar_symmetric_compact_exhaustion {G : Set (Cantor×Cantor)}
    (hG : ∀ᵐ z ∂fairHaar.prod fairHaar, z∈G) :
    ∃ F : ℕ→Set (Cantor×Cantor), Monotone F ∧
      (∀ n, IsCompact (F n) ∧ F n⊆G ∧ SwapInvariant (F n)) ∧
      (∀ᵐ z ∂fairHaar.prod fairHaar,z∈⋃ n,F n) := by
  let μ := fairHaar.prod fairHaar
  have hz : μ Gᶜ=0 := measure_eq_zero_iff_ae_notMem.mpr (hG.mono fun _ x hx=>hx x)
  obtain ⟨N,hGN,mN,nN⟩ := exists_measurable_superset_of_null hz
  let D : Set (Cantor×Cantor) := Nᶜ
  have mD : MeasurableSet D := mN.compl
  have dG : D⊆G := compl_compl G ▸ compl_subset_compl.mpr hGN
  have hD : μ D=1 := by
    dsimp [D]
    rw [measure_compl mN (measure_ne_top _ _),nN,tsub_zero,measure_univ]
  let r (n : ℕ) := ENNReal.ofReal (1-(1/2 : ℝ)^n)
  have hrlim : Tendsto r atTop (𝓝 1) := by
    have hp : Tendsto (fun n : ℕ => 1-(1/2 : ℝ)^n) atTop (𝓝 (1-0)) :=
      tendsto_const_nhds.sub dyadicBudget_tendsto
    simpa [r,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp
  have hr (n : ℕ) : r n<μ D := by
    rw [hD,← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.mpr
      (pow_le_one₀ (by norm_num) (by norm_num)))).mpr
      (sub_lt_self _ (pow_pos (by norm_num) _))
  choose K kD cK hK using fun n=>mD.exists_lt_isCompact (hr n)
  let E (n : ℕ) := ⋃ m∈Finset.range (n+1), K m
  have eE (n : ℕ) : IsClosed (E n) := isClosed_biUnion_finset fun m _=>(cK m).isClosed
  have iE : Monotone E := fun n m hnm =>
    biUnion_mono (Finset.range_subset_range.mpr (Nat.succ_le_succ hnm)) (fun _ _=>Subset.rfl)
  have Ksub (n : ℕ) : K n⊆E n := fun z hz=>mem_iUnion.mpr
    ⟨n,mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),hz⟩⟩
  have eG (n : ℕ) : E n⊆G := by
    intro z hz
    obtain ⟨m,hm⟩ := mem_iUnion.mp hz
    exact dG (kD m ((mem_iUnion.mp hm).choose_spec))
  have fulE : μ (⋃ n,E n)=1 :=
    le_antisymm prob_le_one (le_of_tendsto hrlim (Eventually.of_forall fun n =>
      ((hK n).le.trans (measure_mono (Ksub n))).trans (measure_mono (subset_iUnion E n))))
  let F (n : ℕ) := E n ∩ Prod.swap ⁻¹' E n
  have hEE : ∀ᵐ z ∂μ, z∈⋃ n,E n :=
    (ae_mem_iff_measure_eq (MeasurableSet.iUnion (fun n=>(eE n).measurableSet)).nullMeasurableSet).mpr
      (by simpa using fulE)
  have hES : ∀ᵐ z ∂μ, Prod.swap z∈⋃ n,E n :=
    (Measure.measurePreserving_swap (μ:=fairHaar) (ν:=fairHaar)).quasiMeasurePreserving.ae hEE
  refine ⟨F,fun _ _ h _ p => ⟨iE h p.1,iE h p.2⟩,?_,?_⟩
  · intro n
    refine ⟨((eE n).inter ((eE n).preimage continuous_swap)).isCompact,
      fun _ h=>eG n h.1,?_⟩
    intro p
    simp only [F,mem_inter_iff,mem_preimage,Prod.swap_swap,and_comm]
  · filter_upwards [hEE,hES] with z hz hzs
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    obtain ⟨m,hm⟩ := mem_iUnion.mp hzs
    exact mem_iUnion.mpr ⟨max n m, iE (le_max_left _ _) hn, iE (le_max_right _ _) hm⟩

def commonHaarSection (F : ℕ→Set (Cantor×Cantor)) (m : ℕ) (S : Finset Cantor) : Set Cantor :=
  ⋂ a∈S,dyadicVerticalSection (F m) a

theorem commonHaarSection_closed {F : ℕ→Set (Cantor×Cantor)} (cF : ∀ m, IsClosed (F m))
    (m : ℕ) (S : Finset Cantor) : IsClosed (commonHaarSection F m S) :=
  isClosed_biInter fun a _ => dyadicVerticalSection_closed (cF m) a

theorem mem_commonHaarSection {F : ℕ→Set (Cantor×Cantor)} {m : ℕ} {S : Finset Cantor} {y : Cantor} :
    y∈commonHaarSection F m S ↔ ∀ a∈S, (a,y)∈F m := by
  simp [commonHaarSection,dyadicVerticalSection]

theorem commonHaarSection_monotone {F : ℕ→Set (Cantor×Cantor)} (hF : Monotone F)
    (S : Finset Cantor) : Monotone (fun m=>commonHaarSection F m S) :=
  fun _ _ h _ hy => mem_commonHaarSection.mpr fun a ha => hF h (mem_commonHaarSection.mp hy a ha)

theorem commonHaarSection_antitone {F : ℕ→Set (Cantor×Cantor)} (m : ℕ) :
    Antitone (commonHaarSection F m) :=
  fun _ _ h _ hy => mem_commonHaarSection.mpr fun a ha => mem_commonHaarSection.mp hy a (h ha)

theorem commonHaarSection_gain {F : ℕ→Set (Cantor×Cantor)} (hF : Monotone F)
    (cF : ∀ m, IsClosed (F m)) (S : Finset Cantor) (gS : ∀ a∈S, GoodHaarAnchor F a)
    (r : ℝ≥0∞) (hr : r<1) : ∃ m, r<fairHaar (commonHaarSection F m S) := by
  have hAE : ∀ᵐ y ∂fairHaar, ∀ a∈S, (a,y)∈goodPairBank F :=
    S.eventually_all.mpr fun a ha=>(gS a ha).1
  have hf : ∀ᵐ y ∂fairHaar,y∈⋃ m, commonHaarSection F m S := by
    filter_upwards [hAE] with y hy
    have hm : ∀ᶠ m : ℕ in atTop, ∀ a∈S,(a,y)∈F m :=
      S.eventually_all.mpr fun a ha=>by
        obtain ⟨n,hn⟩ := mem_iUnion.mp (hy a ha)
        exact (eventually_ge_atTop n).mono fun m hm=>hF hm (goodDyadicPairs_subset _ hn)
    obtain ⟨m,hm⟩ := hm.exists
    exact mem_iUnion.mpr ⟨m,mem_commonHaarSection.mpr hm⟩
  have hnum : fairHaar (⋃ m,commonHaarSection F m S)=1 := (ae_mem_iff_measure_eq (MeasurableSet.iUnion
    (fun m=>(commonHaarSection_closed cF m S).measurableSet)).nullMeasurableSet).mp hf |>.trans measure_univ
  have hT := tendsto_measure_iUnion_atTop (μ:=fairHaar) (commonHaarSection_monotone hF S)
  rw [hnum] at hT
  exact ((tendsto_order.mp hT).1 r hr).exists

#print axioms haar_symmetric_compact_exhaustion
#print axioms commonHaarSection_gain

#print axioms haar_joint_goodPair_tendsto
#print axioms haar_sectional_goodPair_tendsto
#print axioms haar_goodAnchor_ae

end
end InvariantsUniversality.Chapter4.Eggleston
