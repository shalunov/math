import PrintedRawMissingTestFubini841

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.MissingMass
noncomputable section

def emptyHitTest : RawHitTest where
  levels _ := ∅
  open_levels _ := isOpen_empty
  budget_levels _ _ := by simp [horizontal]

def testScore {Y : Type*} (q : Tape→QuotientCarrier Y) (κ : Measure (QuotientCarrier Y))
    (T : RawHitTest) : ℝ≥0∞ := ∫⁻ r,κ (testImage q T r) ∂fairHaar

theorem fair_lintegral_bounded (f : Tape→ℝ≥0∞) {c : ℝ≥0∞} (h : ∀ r,f r≤c) :
    (∫⁻ r,f r ∂fairHaar)≤c :=
  (lintegral_mono h).trans_eq (by simp)

theorem fair_lintegral_bounded_ae (f : Tape→ℝ≥0∞) {c : ℝ≥0∞}
    (h : ∀ᵐ r ∂fairHaar,f r≤c) : (∫⁻ r,f r ∂fairHaar)≤c :=
  (lintegral_mono_ae h).trans_eq (by simp)

theorem exists_maximizing_test {Y : Type*} (q : Tape→QuotientCarrier Y)
    (κ : Measure (QuotientCarrier Y)) :
    ∃ T : RawHitTest,∀ U : RawHitTest,testScore q κ U≤testScore q κ T := by
  let S := range (testScore q κ)
  obtain ⟨u,_,ht,hm⟩ := exists_seq_tendsto_sSup (S:=S)
    ⟨testScore q κ emptyHitTest,⟨emptyHitTest,rfl⟩⟩
    ⟨κ univ,by rintro _ ⟨T,rfl⟩; exact fair_lintegral_bounded _ (fun _=>measure_mono (subset_univ _))⟩
  choose ts hs using hm
  refine ⟨testMajorant ts,fun U=>?_⟩
  calc
    testScore q κ U ≤ sSup S := le_sSup ⟨U,rfl⟩
    _ ≤ testScore q κ (testMajorant ts) := le_of_tendsto' ht fun n=>by
      rw [←hs n]
      exact lintegral_mono fun r=>measure_mono (testImage_mono q (testMajorant_contains ts n) r)

def SameModLaw {Y : Type*} (κ : Measure (QuotientCarrier Y)) (A B : Set (QuotientCarrier Y)) : Prop :=
  κ (A\B)=0 ∧ κ (B\A)=0

theorem SameModLaw.symm {Y : Type*} {κ : Measure (QuotientCarrier Y)} {A B : Set (QuotientCarrier Y)}
    (h : SameModLaw κ A B) : SameModLaw κ B A := ⟨h.2,h.1⟩

theorem SameModLaw.measure_eq {Y : Type*} {κ : Measure (QuotientCarrier Y)} {A B : Set (QuotientCarrier Y)}
    (h : SameModLaw κ A B) : κ A=κ B := by
  calc
    κ A = κ (A∩B) := by rw [←measure_sdiff_add_inter A (quotient_measurable B),h.1,zero_add]
    _ = κ (B∩A) := by rw [inter_comm]
    _ = κ B := by rw [←measure_sdiff_add_inter B (quotient_measurable A),h.2,zero_add]

theorem SameModLaw.absolutelyContinuous {Y : Type*} {κ η : Measure (QuotientCarrier Y)}
    {A B : Set (QuotientCarrier Y)} (h : SameModLaw κ A B) (ac : η ≪ κ) :
    SameModLaw η A B := ⟨ac h.1,ac h.2⟩

theorem split_lintegral (ad : RawTapeDeterminacy) (f : (Tape×Tape)→ℝ≥0∞) :
    (∫⁻ z,f z ∂(fairHaar.prod fairHaar))=∫⁻ r,f (split r) ∂fairHaar := by
  have hf := rawTapeDet_prod_aemeasurable ad (fairHaar.prod fairHaar) f
  have e : fairHaar.map split=fairHaar.prod fairHaar := split_fair_independent
  have h := lintegral_map' (e.symm ▸ hf) split_continuous.measurable.aemeasurable
  exact (congrArg (fun μ : Measure (Tape×Tape)=>∫⁻ z,f z ∂μ) e).symm.trans h

theorem split_first_lintegral (ad : RawTapeDeterminacy) (f : Tape→ℝ≥0∞) :
    (∫⁻ r,f (split r).1 ∂fairHaar)=∫⁻ r,f r ∂fairHaar := by
  have hf := rawTapeDet_aemeasurable ad fairHaar f
  have hm := (continuous_fst : Continuous (Prod.fst : Tape×Tape→Tape)).comp split_continuous
  exact (lintegral_map' (first_split_fair.symm ▸ hf) hm.measurable.aemeasurable).symm.trans
    (congrArg (fun μ : Measure Tape=>∫⁻ r,f r ∂μ) first_split_fair)

theorem split_second_lintegral (ad : RawTapeDeterminacy) (f : Tape→ℝ≥0∞) :
    (∫⁻ r,f (split r).2 ∂fairHaar)=∫⁻ r,f r ∂fairHaar := by
  have hf := rawTapeDet_aemeasurable ad fairHaar f
  have hm := (continuous_snd : Continuous (Prod.snd : Tape×Tape→Tape)).comp split_continuous
  exact (lintegral_map' (second_split_fair.symm ▸ hf) hm.measurable.aemeasurable).symm.trans
    (congrArg (fun μ : Measure Tape=>∫⁻ r,f r ∂μ) second_split_fair)

theorem ae_scores_equal_of_lintegral (ad : RawTapeDeterminacy) {f g : Tape→ℝ≥0∞}
    {c : ℝ≥0∞} (hc : c≠∞) (bf : ∀ r,f r≤c) (h : ∀ r,f r≤g r)
    (i : (∫⁻ r,g r ∂fairHaar)≤∫⁻ r,f r ∂fairHaar) : f=ᵐ[fairHaar]g :=
  ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall h)
    (ne_top_of_le_ne_top hc (fair_lintegral_bounded f bf))
    (rawTapeDet_aemeasurable ad fairHaar g) i

theorem exists_common_test_image (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (κ : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ]
    (T : RawHitTest) (best : ∀ U,testScore q κ U≤testScore q κ T) :
    ∃ D : Set (QuotientCarrier Y),∀ᵐ r ∂fairHaar,SameModLaw κ (testImage q T r) D := by
  let A := testImage q T
  let a : (Tape×Tape)→ℝ≥0∞ := fun z=>κ (A z.1)
  let b : (Tape×Tape)→ℝ≥0∞ := fun z=>κ (A z.2)
  let g : (Tape×Tape)→ℝ≥0∞ := fun z=>κ (A z.1 ∪ A z.2)
  have upper : (∫⁻ z,g z ∂(fairHaar.prod fairHaar))≤testScore q κ T := by
    rw [split_lintegral ad g]
    exact (lintegral_mono fun r=>measure_mono (testCombineSplit_image q T r)).trans (best _)
  have pa : (∫⁻ z,a z ∂(fairHaar.prod fairHaar))=testScore q κ T := by
    rw [split_lintegral ad a]
    exact split_first_lintegral ad (fun r=>κ (A r))
  have pb : (∫⁻ z,b z ∂(fairHaar.prod fairHaar))=testScore q κ T := by
    rw [split_lintegral ad b]
    exact split_second_lintegral ad (fun r=>κ (A r))
  have ha : a =ᵐ[fairHaar.prod fairHaar] g :=
    ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall fun _=>measure_mono subset_union_left)
      (pa.trans_ne (ne_top_of_le_ne_top (measure_ne_top κ univ)
        (fair_lintegral_bounded _ (fun _=>measure_mono (subset_univ _)))))
      (rawTapeDet_prod_aemeasurable ad (fairHaar.prod fairHaar) g) (upper.trans_eq pa.symm)
  have hb : b =ᵐ[fairHaar.prod fairHaar] g :=
    ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall fun _=>measure_mono subset_union_right)
      (pb.trans_ne (ne_top_of_le_ne_top (measure_ne_top κ univ)
        (fair_lintegral_bounded _ (fun _=>measure_mono (subset_univ _)))))
      (rawTapeDet_prod_aemeasurable ad (fairHaar.prod fairHaar) g) (upper.trans_eq pb.symm)
  have both : ∀ᵐ z ∂(fairHaar.prod fairHaar),SameModLaw κ (A z.2) (A z.1) := by
    filter_upwards [ha,hb] with z ea eb
    change κ (A z.1)=κ (A z.1∪A z.2) at ea
    change κ (A z.2)=κ (A z.1∪A z.2) at eb
    constructor
    · rw [measure_sdiff' _ (quotient_measurable (A z.1)).nullMeasurableSet (measure_ne_top κ _),
        union_comm,←ea,tsub_self]
    · rw [measure_sdiff' _ (quotient_measurable (A z.2)).nullMeasurableSet (measure_ne_top κ _),
        ←eb,tsub_self]
  obtain ⟨r,h⟩ := (Measure.ae_ae_of_ae_prod both).exists
  exact ⟨A r,h⟩

theorem tests_contained_mod_law (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (κ : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ]
    (T : RawHitTest) (best : ∀ U,testScore q κ U≤testScore q κ T)
    (D : Set (QuotientCarrier Y)) (eq : ∀ᵐ r ∂fairHaar,SameModLaw κ (testImage q T r) D)
    (U : RawHitTest) : ∀ᵐ r ∂fairHaar,κ (testImage q U r\D)=0 := by
  let A := testImage q T
  let B := testImage q U
  let W := testPairMajorant T U
  have ee : (fun r=>κ (A r))=ᵐ[fairHaar](fun r=>κ (A r∪B r)) :=
    ae_scores_equal_of_lintegral ad (measure_ne_top κ univ) (fun _=>measure_mono (subset_univ _))
      (fun _=>measure_mono subset_union_left)
      ((lintegral_mono fun r=>measure_mono (union_subset
        (testImage_mono q (testPairMajorant_left T U) r)
        (testImage_mono q (testPairMajorant_right T U) r))).trans (best W))
  filter_upwards [ee,eq] with r e h
  have b : κ (B r\A r)=0 := by
    change κ (A r)=κ (A r∪B r) at e
    rw [measure_sdiff' _ (quotient_measurable (A r)).nullMeasurableSet (measure_ne_top κ _),
        union_comm,←e,tsub_self]
  apply measure_mono_null (t:=(B r\A r) ∪ (A r\D))
  · intro y hy
    by_cases m : y∈A r
    · exact Or.inr ⟨m,hy.2⟩
    · exact Or.inl ⟨hy.1,m⟩
  · exact measure_union_null b h.1

theorem tests_null_on_complement (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (κ : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ]
    (T : RawHitTest) (best : ∀ U,testScore q κ U≤testScore q κ T)
    (D : Set (QuotientCarrier Y)) (eq : ∀ᵐ r ∂fairHaar,SameModLaw κ (testImage q T r) D)
    (η : Measure (QuotientCarrier Y)) (ac : η ≪ κ) : NoRawHit q (η.restrict Dᶜ) := by
  intro U
  filter_upwards [tests_contained_mod_law ad q κ T best D eq U] with r hr
  rw [Measure.restrict_apply (quotient_measurable _)]
  exact ac hr

#print axioms exists_maximizing_test
#print axioms exists_common_test_image
#print axioms tests_null_on_complement
end
end InvariantsUniversality.Chapter8.MissingMass
