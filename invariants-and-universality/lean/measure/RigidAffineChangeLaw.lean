module
public import RigidBaseRecognition
import all RigidBaseRecognition
import all MeasureGeometry
import all Solution
public section
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {K : Set V} {L : Set W}
theorem scaledDifference_eq_barycentric {x y u v : V} {c : ℝ} (hc : 0≤c) :
    x-y=c • (u-v) ↔ (1/(1+c)) • x + (c/(1+c)) • v =
      (1/(1+c)) • y + (c/(1+c)) • u := by
  let a : ℝ := 1/(1+c)
  have ha : a≠0 := by dsimp [a]; exact div_ne_zero one_ne_zero (by linarith)
  have he : c/(1+c)=a*c := by dsimp [a]; rw [one_div,div_eq_mul_inv,mul_comm]
  rw [he]
  change _ ↔ a • x + (a*c) • v = a • y + (a*c) • u
  rw [← smul_smul a c v,← smul_smul a c u,← smul_add,← smul_add]
  constructor
  · intro h
    apply congrArg (fun w : V => a • w)
    rw [smul_sub] at h
    apply sub_eq_zero.mp
    calc
      x+c • v-(y+c • u) = (x-y)-(c • u-c • v) := by abel
      _ = 0 := by rw [h,sub_self]
  · intro h
    have h' : a • ((x+c • v)-(y+c • u))=0 := by rw [smul_sub,h,sub_self]
    have h'' := (smul_eq_zero.mp h').resolve_left ha
    rw [smul_sub]
    apply sub_eq_zero.mp
    calc
      (x-y)-(c • u-c • v) = x+c • v-(y+c • u) := by abel
      _ = 0 := h''

theorem affineEquiv_scaledDifference_eq (hK : Convex ℝ K) (_hL : Convex ℝ L)
    (t : K ≃ L) (ht : IsAffineEquivOn hK t) {c : ℝ} (hc : 0≤c)
    (x y u v : K) :
    (x.1-y.1=c • (u.1-v.1)) ↔ ((t x).1-(t y).1=c • ((t u).1-(t v).1)) := by
  rw [scaledDifference_eq_barycentric hc,scaledDifference_eq_barycentric hc]
  let a : ℝ := 1/(1+c)
  let b : ℝ := c/(1+c)
  have h₀ : 0 ≤ 1+c := by linarith
  have ha : 0≤a := div_nonneg zero_le_one h₀
  have hb : 0≤b := div_nonneg hc h₀
  have hab : a+b=1 := by dsimp [a,b]; rw [← add_div,div_self (by linarith)]
  let z₁ : K := ⟨a • x.1+b • v.1,hK x.2 v.2 ha hb hab⟩
  let z₂ : K := ⟨a • y.1+b • u.1,hK y.2 u.2 ha hb hab⟩
  change z₁.1=z₂.1 ↔ _
  rw [← ht x v a b ha hb hab,← ht y u a b ha hb hab]
  change z₁.1=z₂.1 ↔ (t z₁).1=(t z₂).1
  exact ⟨fun h => congrArg Subtype.val (congrArg t (Subtype.ext h)),
    fun h => congrArg Subtype.val (t.injective (Subtype.ext h))⟩

#print axioms affineEquiv_scaledDifference_eq
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S → X} (hp : Measurable p) {q : Ω → Z} (hq : Measurable q)
variable {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable (hP : ∀ y, (P y).map p=μ) (hQ : ∀ y, (T y).map q=ν)

theorem signedJordan_restrict_pos (z : SignedMeasure S) {A : Set S} (hA : MeasurableSet A) :
    (show SignedMeasure S from z.restrict A).toJordanDecomposition.posPart =
      z.toJordanDecomposition.posPart.restrict A := by
  let a := z.toJordanDecomposition.posPart
  let b := z.toJordanDecomposition.negPart
  let J : JordanDecomposition S := ⟨a.restrict A,b.restrict A,
    z.toJordanDecomposition.mutuallySingular.mono Measure.restrict_le_self Measure.restrict_le_self⟩
  apply congrArg JordanDecomposition.posPart (SignedMeasure.toJordanDecomposition_eq
    (j := J) ?_)
  change z.restrict A = (a.restrict A).toSignedMeasure-(b.restrict A).toSignedMeasure
  rw [← VectorMeasure.restrict_toSignedMeasure hA,← VectorMeasure.restrict_toSignedMeasure hA,
    ← VectorMeasure.restrict_sub]
  exact congrArg (fun w : SignedMeasure S => w.restrict A) (signed_eq_diff_parts z)

include hp in
theorem physicalPaste_signed_difference {A : Set X} (hA : MeasurableSet A) {x y w : Y}
    (h : P w = physicalPaste P p A x y) :
    (P w).toSignedMeasure-(P y).toSignedMeasure =
      ((P x).toSignedMeasure-(P y).toSignedMeasure).restrict (p ⁻¹' A) := by
  rw [Measure.toSignedMeasure_congr h]
  change ((P x).restrict (p ⁻¹' A)+(P y).restrict (p ⁻¹' A)ᶜ).toSignedMeasure -
    (P y).toSignedMeasure = _
  rw [Measure.toSignedMeasure_add,VectorMeasure.restrict_sub,
    VectorMeasure.restrict_toSignedMeasure (hp hA),VectorMeasure.restrict_toSignedMeasure (hp hA)]
  have e : (P y).toSignedMeasure = ((P y).restrict (p ⁻¹' A)).toSignedMeasure +
      ((P y).restrict (p ⁻¹' A)ᶜ).toSignedMeasure :=
    (Measure.toSignedMeasure_congr (Measure.restrict_add_restrict_compl (hp hA))).symm.trans
      (Measure.toSignedMeasure_add _ _)
  nth_rw 1 [e]
  abel

include hp hq hP hQ in
/-- The printed affine local-order recovery, in exact measure form.
The test is simultaneous on every actual pair of matching cuts,
without identifying points of the two base spaces. -/
theorem affineLift_matched_cut_overlap_thresholds [Nonempty Y]
    (hFull : GeneratedCompleteLiftFamily P p μ) (hFull' : GeneratedCompleteLiftFamily T q ν)
    (t : signedLiftSet P ≃ signedLiftSet T) (ht : IsAffineEquivOn (signedLiftSet_convex hp hP hFull) t)
    (hrow : ∀ j : Y, t (signedLiftMember P j) = signedLiftMember T j)
    {A : Set X} {B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hm : PhysicalCutMatch P T p q A B)
    {c : ℝ≥0} (hc : c≠0) (x y : Y) :
    ((((P x).toSignedMeasure-(P y).toSignedMeasure).toJordanDecomposition.posPart).map p).restrict A ≤
       (c : ℝ≥0∞) • μ ↔
    ((((T x).toSignedMeasure-(T y).toSignedMeasure).toJordanDecomposition.posPart).map q).restrict B ≤
       (c : ℝ≥0∞) • ν := by
  obtain ⟨w,hw⟩ := physicalPaste_exists hp hP hFull hA x y
  have hw' := (hm x y w).mp hw
  have hL := physicalPaste_signed_difference hp hA hw
  have hR := physicalPaste_signed_difference hq hB hw'
  have hLm : (P w).toSignedMeasure-(P y).toSignedMeasure ∈ Submodule.span ℝ (liftDifferenceSet P) :=
    Submodule.subset_span ⟨(w,y),rfl⟩
  have hRm : (T w).toSignedMeasure-(T y).toSignedMeasure ∈ Submodule.span ℝ (liftDifferenceSet T) :=
    Submodule.subset_span ⟨(w,y),rfl⟩
  have gL := liftDifference_exactGauge hp hP hFull hLm hc
  have gR := liftDifference_exactGauge hq hQ hFull' hRm hc
  have eL : (((P w).toSignedMeasure-(P y).toSignedMeasure).toJordanDecomposition.posPart).map p =
      ((((P x).toSignedMeasure-(P y).toSignedMeasure).toJordanDecomposition.posPart).map p).restrict A := by
    rw [hL,signedJordan_restrict_pos _ (hp hA),Measure.restrict_map hp hA]
  have eR : (((T w).toSignedMeasure-(T y).toSignedMeasure).toJordanDecomposition.posPart).map q =
      ((((T x).toSignedMeasure-(T y).toSignedMeasure).toJordanDecomposition.posPart).map q).restrict B := by
    rw [hR,signedJordan_restrict_pos _ (hq hB),Measure.restrict_map hq hB]
  rw [eL] at gL
  rw [eR] at gR
  rw [← gL,← gR]
  have he (i j : Y) : (P w).toSignedMeasure-(P y).toSignedMeasure =
      c • ((P i).toSignedMeasure-(P j).toSignedMeasure) ↔
    (T w).toSignedMeasure-(T y).toSignedMeasure =
      c • ((T i).toSignedMeasure-(T j).toSignedMeasure) := by
    have e := affineEquiv_scaledDifference_eq (signedLiftSet_convex hp hP hFull)
      (signedLiftSet_convex hq hQ hFull') t ht c.2
      (signedLiftMember P w) (signedLiftMember P y) (signedLiftMember P i) (signedLiftMember P j)
    rw [hrow w,hrow y,hrow i,hrow j] at e
    exact e
  exact ⟨fun ⟨i,j,h⟩ => ⟨i,j,(he i j).mp h⟩,fun ⟨i,j,h⟩ => ⟨i,j,(he i j).mpr h⟩⟩

#print axioms affineLift_matched_cut_overlap_thresholds
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal
set_option maxHeartbeats 400000
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable {μ θ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]

theorem eventMeasureAlgebra_iSup_ofSet {f : ℕ → Set X} (hf : ∀ i, MeasurableSet (f i)) :
    (⨆ i, EventMeasureAlgebra.ofSet μ (hf i)) =
      EventMeasureAlgebra.ofSet μ (MeasurableSet.iUnion hf) := by
  apply le_antisymm
  · apply iSup_le
    intro i
    exact Measure.restrict_mono (subset_iUnion f i) le_rfl
  · let a : EventMeasureAlgebra μ := ⨆ i, EventMeasureAlgebra.ofSet μ (hf i)
    change μ.restrict (⋃ i, f i) ≤ a.1
    have h (i : ℕ) : μ.restrict (f i) ≤ a.1 :=
      (le_iSup (fun i => EventMeasureAlgebra.ofSet μ (hf i)) i :
        EventMeasureAlgebra.ofSet μ (hf i) ≤ a)
    rw [a.rep_restrict] at h ⊢
    apply (restrict_le_iff_event_aeLE μ (MeasurableSet.iUnion hf) a.rep_measurable).mpr
    have h' (i : ℕ) : ∀ᵐ x ∂μ, x∈f i → x∈a.rep :=
      (restrict_le_iff_event_aeLE μ (hf i) a.rep_measurable).mp (h i)
    filter_upwards [ae_all_iff.mpr h'] with x hx
    intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact hx i hi

omit [IsFiniteMeasure μ] in
theorem eventMeasureAlgebra_rep_ofSet_ae {A : Set X} (hA : MeasurableSet A) :
    (EventMeasureAlgebra.ofSet μ hA).rep =ᵐ[μ] A := by
  let a := EventMeasureAlgebra.ofSet μ hA
  exact (EventMeasureAlgebra.ofSet_eq_iff μ a.rep_measurable hA).mp
    (Subtype.ext a.rep_restrict.symm)

theorem eventMeasureAlgebra_ofSet_eq_bot_iff {A : Set X} (hA : MeasurableSet A) :
    EventMeasureAlgebra.ofSet μ hA = ⊥ ↔ μ A=0 := by
  rw [← EventMeasureAlgebra.ofSet_bot μ]
  simp only [Subtype.ext_iff]
  change μ.restrict A = μ.restrict ∅ ↔ _
  rw [Measure.restrict_empty,Measure.restrict_eq_zero]

theorem eventMeasureAlgebra_rep_zero_iff (a : EventMeasureAlgebra μ) :
    μ a.rep=0 ↔ a=⊥ := by
  rw [← eventMeasureAlgebra_ofSet_eq_bot_iff a.rep_measurable]
  have e : EventMeasureAlgebra.ofSet μ a.rep_measurable = a := Subtype.ext a.rep_restrict.symm
  rw [e]

theorem eventMeasureAlgebra_rep_measure_iSup (hθ : θ ≪ μ) (f : ℕ → EventMeasureAlgebra μ)
    (hd : Pairwise (Disjoint on f)) : θ (⨆ i, f i).rep=∑' i, θ (f i).rep := by
  have eqc (i : ℕ) : EventMeasureAlgebra.ofSet μ (f i).rep_measurable = f i :=
    Subtype.ext (f i).rep_restrict.symm
  have hD : Pairwise (AEDisjoint θ on fun i => (f i).rep) := by
    intro i j hij
    change θ ((f i).rep ∩ (f j).rep)=0
    apply hθ
    apply (eventMeasureAlgebra_ofSet_eq_bot_iff ((f i).rep_measurable.inter (f j).rep_measurable)).mp
    rw [← EventMeasureAlgebra.ofSet_inf μ (f i).rep_measurable (f j).rep_measurable,eqc,eqc]
    exact (hd hij).eq_bot
  have hu : EventMeasureAlgebra.ofSet μ (MeasurableSet.iUnion (fun i => (f i).rep_measurable)) = ⨆ i, f i := by
    rw [← eventMeasureAlgebra_iSup_ofSet (μ := μ) (fun i => (f i).rep_measurable)]
    simp only [eqc]
  calc
    _ = θ (⋃ i, (f i).rep) := by
      rw [← hu]
      exact measure_congr ((eventMeasureAlgebra_rep_ofSet_ae
        (MeasurableSet.iUnion (fun i => (f i).rep_measurable))).filter_mono hθ.ae_le)
    _ = _ := measure_iUnion₀ hD (fun i => (f i).rep_measurable.nullMeasurableSet)

/-- A physical pushforward along a complete measure-algebra isomorphism.
The argument does not invent a map of underlying points. -/
def pushAlongEventAlgebra (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (hθ : θ ≪ μ) : Measure Z :=
  Measure.ofMeasurable (fun _ hB => θ (φ.symm (EventMeasureAlgebra.ofSet ν hB)).rep) (by
    rw [EventMeasureAlgebra.ofSet_bot,φ.symm.map_bot]
    exact hθ ((eventMeasureAlgebra_rep_zero_iff _).mpr rfl)) (by
    intro f hf hd
    rw [← eventMeasureAlgebra_iSup_ofSet (μ := ν) hf,φ.symm.map_iSup]
    apply eventMeasureAlgebra_rep_measure_iSup hθ
    intro i j hij
    apply disjoint_iff.mpr
    rw [← φ.symm.map_inf,EventMeasureAlgebra.ofSet_inf]
    have e : f i∩f j=∅ := (hd hij).eq_bot
    exact (congrArg φ.symm (show EventMeasureAlgebra.ofSet ν ((hf i).inter (hf j)) = ⊥ from
      (eventMeasureAlgebra_ofSet_eq_bot_iff _).mpr (by rw [e,measure_empty]))).trans φ.symm.map_bot)

theorem pushAlongEventAlgebra_apply (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (hθ : θ ≪ μ) {B : Set Z} (hB : MeasurableSet B) :
    pushAlongEventAlgebra φ hθ B = θ (φ.symm (EventMeasureAlgebra.ofSet ν hB)).rep :=
  Measure.ofMeasurable_apply B hB

theorem pushAlongEventAlgebra_AC (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (hθ : θ ≪ μ) : pushAlongEventAlgebra φ hθ ≪ ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro B hB h0
  rw [pushAlongEventAlgebra_apply φ hθ hB,
    (eventMeasureAlgebra_ofSet_eq_bot_iff hB).mpr h0,φ.symm.map_bot]
  exact hθ ((eventMeasureAlgebra_rep_zero_iff _).mpr rfl)

theorem pushAlongEventAlgebra_univ (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (hθ : θ ≪ μ) : pushAlongEventAlgebra φ hθ univ = θ univ := by
  rw [pushAlongEventAlgebra_apply φ hθ MeasurableSet.univ,EventMeasureAlgebra.ofSet_top,φ.symm.map_top]
  rw [← EventMeasureAlgebra.ofSet_top μ]
  exact measure_congr ((eventMeasureAlgebra_rep_ofSet_ae MeasurableSet.univ).filter_mono hθ.ae_le)

instance pushAlongEventAlgebra_finite (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (hθ : θ ≪ μ) [IsFiniteMeasure θ] : IsFiniteMeasure (pushAlongEventAlgebra φ hθ) :=
  ⟨by rw [pushAlongEventAlgebra_univ]; exact measure_lt_top _ _⟩

theorem pushBaseAlongEventAlgebra_reverse_AC (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν) :
    ν ≪ pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ ≪ μ) := by
  apply Measure.AbsolutelyContinuous.mk
  intro B hB e
  rw [pushAlongEventAlgebra_apply _ _ hB,eventMeasureAlgebra_rep_zero_iff] at e
  apply (eventMeasureAlgebra_ofSet_eq_bot_iff hB).mp
  exact φ.symm.injective (e.trans φ.symm.map_bot.symm)

theorem pushBaseAlongEventAlgebra_J (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν) :
    let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ ≪ μ)
    let J := m.rnDeriv ν
    ν.withDensity J = m ∧ (∀ᵐ z ∂ν, 0 < J z ∧ J z < ⊤) := by
  intro m J
  have ha : m ≪ ν := pushAlongEventAlgebra_AC _ _
  have hb : ν ≪ m := pushBaseAlongEventAlgebra_reverse_AC φ
  exact ⟨Measure.withDensity_rnDeriv_eq _ _ ha,
    ((Measure.rnDeriv_pos ha).filter_mono hb.ae_le).and (Measure.rnDeriv_lt_top m ν)⟩

#print axioms pushAlongEventAlgebra_apply
#print axioms pushBaseAlongEventAlgebra_J
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option maxHeartbeats 450000
set_option linter.style.haveILetI false
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable {μ θ η : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]

theorem pushAlongEventAlgebra_apply_image (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (hθ : θ ≪ μ) {A : Set X} {B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : φ (EventMeasureAlgebra.ofSet μ hA) = EventMeasureAlgebra.ofSet ν hB) :
    pushAlongEventAlgebra φ hθ B = θ A := by
  rw [pushAlongEventAlgebra_apply φ hθ hB,← h,φ.symm_apply_apply]
  exact measure_congr ((eventMeasureAlgebra_rep_ofSet_ae hA).filter_mono hθ.ae_le)

theorem pushAlongEventAlgebra_le_iff (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (hθ : θ ≪ μ) (hη : η ≪ μ) :
    pushAlongEventAlgebra φ hθ ≤ pushAlongEventAlgebra φ hη ↔ θ≤η := by
  constructor
  · intro h
    apply Measure.le_iff.mpr
    intro A hA
    let b := φ (EventMeasureAlgebra.ofSet μ hA)
    have e : φ (EventMeasureAlgebra.ofSet μ hA) = EventMeasureAlgebra.ofSet ν b.rep_measurable :=
      Subtype.ext b.rep_restrict
    have hh := h b.rep
    rwa [pushAlongEventAlgebra_apply_image φ hθ hA b.rep_measurable e,
      pushAlongEventAlgebra_apply_image φ hη hA b.rep_measurable e] at hh
  · intro h
    apply Measure.le_iff.mpr
    intro B hB
    rw [pushAlongEventAlgebra_apply φ hθ hB,pushAlongEventAlgebra_apply φ hη hB]
    exact h _

theorem pushAlongEventAlgebra_smul (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (hθ : θ ≪ μ) (c : ℝ≥0∞) :
    pushAlongEventAlgebra φ (Measure.smul_absolutelyContinuous.trans hθ : c • θ ≪ μ) =
      c • pushAlongEventAlgebra φ hθ := by
  ext B hB
  rw [pushAlongEventAlgebra_apply _ _ hB,Measure.smul_apply,Measure.smul_apply,
    pushAlongEventAlgebra_apply _ _ hB]

theorem pushAlongEventAlgebra_restrict (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (hθ : θ ≪ μ) {A : Set X} {B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : φ (EventMeasureAlgebra.ofSet μ hA)=EventMeasureAlgebra.ofSet ν hB) :
    pushAlongEventAlgebra φ ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hθ :
      θ.restrict A ≪ μ) = (pushAlongEventAlgebra φ hθ).restrict B := by
  ext C hC
  let a := φ.symm (EventMeasureAlgebra.ofSet ν hC)
  have ea : a = EventMeasureAlgebra.ofSet μ a.rep_measurable := Subtype.ext a.rep_restrict
  have e : φ (EventMeasureAlgebra.ofSet μ (a.rep_measurable.inter hA)) =
      EventMeasureAlgebra.ofSet ν (hC.inter hB) := by
    rw [← EventMeasureAlgebra.ofSet_inf μ a.rep_measurable hA, φ.map_inf,← ea,h]
    change φ (φ.symm (EventMeasureAlgebra.ofSet ν hC)) ⊓ _ = _
    rw [φ.apply_symm_apply]
    exact EventMeasureAlgebra.ofSet_inf ν hC hB
  rw [pushAlongEventAlgebra_apply _ _ hC,Measure.restrict_apply hC,
      pushAlongEventAlgebra_apply_image φ hθ (a.rep_measurable.inter hA) (hC.inter hB) e]
  exact Measure.restrict_apply a.rep_measurable

theorem pushAlongEventAlgebra_restrict_le (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (hθ : θ ≪ μ) {A : Set X} {B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : φ (EventMeasureAlgebra.ofSet μ hA)=EventMeasureAlgebra.ofSet ν hB) (c : ℝ≥0∞) :
    θ.restrict A ≤ c • μ ↔
      (pushAlongEventAlgebra φ hθ).restrict B ≤
       c • pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ) := by
  rw [← pushAlongEventAlgebra_restrict φ hθ hA hB h,
    ← pushAlongEventAlgebra_smul φ (Measure.AbsolutelyContinuous.rfl : μ≪μ),
    pushAlongEventAlgebra_le_iff]

variable {m : Measure X} [IsFiniteMeasure m]

/-- Domination of finite absolutely continuous measures reflects
pointwise almost-everywhere domination of their nonnegative densities. -/
theorem withDensity_le_reflect {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [IsFiniteMeasure (m.withDensity f)] [IsFiniteMeasure (m.withDensity g)]
    (h : m.withDensity f≤m.withDensity g) : f ≤ᵐ[m] g := by
  let d := m.withDensity g-m.withDensity f
  have hD : (d+m.withDensity f)=m.withDensity g := Measure.sub_add_cancel_of_le h
  have hd₀ : IsFiniteMeasure d := isFiniteMeasure_of_le (m.withDensity g) Measure.sub_le
  have hDm : d ≪ m := (Measure.absolutelyContinuous_of_le Measure.sub_le).trans (withDensity_absolutelyContinuous _ _)
  have he := Measure.rnDeriv_add d (m.withDensity f) m
  rw [hD] at he
  filter_upwards [he,Measure.rnDeriv_withDensity m hf,Measure.rnDeriv_withDensity m hg] with x hx hxF hxG
  have e : g x=d.rnDeriv m x + f x := by simpa only [Pi.add_apply,hxF,hxG] using hx
  exact e ▸ le_add_self

theorem withDensity_restrict_le_smul_iff {f : X → ℝ≥0∞} (hf : Measurable f) [IsFiniteMeasure (m.withDensity f)]
    {A : Set X} (hA : MeasurableSet A) (c : ℝ≥0∞) (hc : c≠⊤) :
    (m.withDensity f).restrict A ≤ c • m ↔ ∀ᵐ x ∂m, x∈A → f x≤c := by
  rw [restrict_withDensity hA,← withDensity_indicator hA,← withDensity_const]
  haveI : IsFiniteMeasure (m.withDensity (A.indicator f)) :=
    isFiniteMeasure_of_le (m.withDensity f) (withDensity_mono (Eventually.of_forall (indicator_le_self' (fun _ _ => zero_le))))
  haveI : IsFiniteMeasure (m.withDensity (fun _ => c)) := by
    rw [withDensity_const]
    exact ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_lt_top _ _)⟩
  constructor
  · intro h
    exact (withDensity_le_reflect (hf.indicator hA) measurable_const h).mono (fun x hx hX =>
      (indicator_of_mem hX f).symm ▸ hx)
  · intro h
    apply withDensity_mono
    filter_upwards [h] with x hx
    by_cases hX : x∈A
    · rw [indicator_of_mem hX]
      exact hx hX
    · rw [indicator_of_notMem hX]
      exact zero_le

theorem withDensity_eq_of_restriction_thresholds {f g : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    [IsFiniteMeasure (m.withDensity f)] [IsFiniteMeasure (m.withDensity g)]
    (h : ∀ (A : Set X), MeasurableSet A → ∀ c : ℝ≥0, c≠0 →
      ((m.withDensity f).restrict A ≤ (c : ℝ≥0∞) • m ↔
       (m.withDensity g).restrict A ≤ (c : ℝ≥0∞) • m)) :
    m.withDensity f=m.withDensity g := by
  apply withDensity_congr_ae
  have htest (c : ℝ≥0) (hc : c≠0) : ∀ᵐ x ∂m, (f x≤(c : ℝ≥0∞)) ↔ (g x≤(c : ℝ≥0∞)) := by
    let A := {x | f x≤(c : ℝ≥0∞)}
    let B := {x | g x≤(c : ℝ≥0∞)}
    have hA : MeasurableSet A := measurableSet_le hf measurable_const
    have hB : MeasurableSet B := measurableSet_le hg measurable_const
    have e₁ := (h A hA c hc).mp ((withDensity_restrict_le_smul_iff hf hA _ ENNReal.coe_ne_top).mpr
      (Eventually.of_forall fun _ hx => hx))
    have e₂ := (h B hB c hc).mpr ((withDensity_restrict_le_smul_iff hg hB _ ENNReal.coe_ne_top).mpr
      (Eventually.of_forall fun _ hx => hx))
    filter_upwards [(withDensity_restrict_le_smul_iff hg hA _ ENNReal.coe_ne_top).mp e₁,
      (withDensity_restrict_le_smul_iff hf hB _ ENNReal.coe_ne_top).mp e₂] with x hx hy
    exact ⟨hx,hy⟩
  have ht (r : ℚ) : ∀ᵐ x ∂m, 0<(r:ℝ).toNNReal →
      ((f x≤((r:ℝ).toNNReal : ℝ≥0∞)) ↔ (g x≤((r:ℝ).toNNReal : ℝ≥0∞))) := by
    by_cases hr : 0<(r:ℝ).toNNReal
    · exact (htest _ (ne_of_gt hr)).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => False.elim (hr h))
  filter_upwards [ae_all_iff.mpr ht] with x hx
  apply le_antisymm
  · by_contra! hh
    obtain ⟨r,_,e₁,e₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hh
    have hr : 0 < (r:ℝ).toNNReal := ENNReal.coe_pos.mp (zero_le.trans_lt e₁)
    exact (not_le_of_gt e₂) ((hx r hr).mpr e₁.le)
  · by_contra! hh
    obtain ⟨r,_,e₁,e₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hh
    have hr : 0 < (r:ℝ).toNNReal := ENNReal.coe_pos.mp (zero_le.trans_lt e₁)
    exact (not_le_of_gt e₂) ((hx r hr).mp e₁.le)

#print axioms pushAlongEventAlgebra_restrict_le
#print axioms withDensity_eq_of_restriction_thresholds
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option linter.style.haveILetI false
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable {μ θ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure θ]
variable {ν ζ : Measure Z} [IsFiniteMeasure ν] [IsFiniteMeasure ζ]

theorem pushAlongEventAlgebra_changeOfLaw
    (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (hθ : θ≪μ) (hζ : ζ≪ν) (hζle : ζ≤ν)
    (h : ∀ (A : Set X) (B : Set Z) (hA : MeasurableSet A) (hB : MeasurableSet B),
      φ (EventMeasureAlgebra.ofSet μ hA)=EventMeasureAlgebra.ofSet ν hB →
      ∀ c : ℝ≥0, c≠0 → (θ.restrict A ≤ (c : ℝ≥0∞) • μ ↔ ζ.restrict B ≤ (c : ℝ≥0∞) • ν)) :
    let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
    let J := m.rnDeriv ν
    pushAlongEventAlgebra φ hθ = ζ.withDensity J := by
  intro m J
  let u := pushAlongEventAlgebra φ hθ
  let f := u.rnDeriv m
  let g := ζ.rnDeriv ν
  have hJ := pushBaseAlongEventAlgebra_J φ
  have hm : ν.withDensity J = m := hJ.1
  have hνm : ν≪m := pushBaseAlongEventAlgebra_reverse_AC φ
  have hmν : m≪ν := pushAlongEventAlgebra_AC φ _
  have hum : u≪m := (pushAlongEventAlgebra_AC φ hθ).trans hνm
  have heF : m.withDensity f=u := Measure.withDensity_rnDeriv_eq _ _ hum
  have heG : ν.withDensity g=ζ := Measure.withDensity_rnDeriv_eq _ _ hζ
  have heG' : m.withDensity g=ζ.withDensity J := by
    rw [← hm,← withDensity_mul _ (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _),
      mul_comm,withDensity_mul _ (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _),heG]
  haveI : IsFiniteMeasure (m.withDensity f) := by rw [heF]; infer_instance
  haveI : IsFiniteMeasure (ν.withDensity g) := by rw [heG]; infer_instance
  haveI : IsFiniteMeasure (ν.withDensity (fun _ => (1 : ℝ≥0∞))) := by rw [withDensity_const,one_smul]; infer_instance
  have hgn : ν.withDensity g≤ν.withDensity (fun _ => (1 : ℝ≥0∞)) := by rwa [heG,withDensity_const,one_smul]
  have hg' : g ≤ᵐ[ν] (fun _ => (1 : ℝ≥0∞)) := withDensity_le_reflect
    (Measure.measurable_rnDeriv _ _) measurable_const hgn
  have hm_g_le : m.withDensity g ≤ m := (withDensity_mono (hg'.filter_mono hmν.ae_le)).trans_eq
    (by rw [withDensity_const,one_smul])
  haveI : IsFiniteMeasure (m.withDensity g) := isFiniteMeasure_of_le m hm_g_le
  change u = _
  rw [← heF,← heG']
  apply withDensity_eq_of_restriction_thresholds (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _)
  intro B hB c hc
  let a := φ.symm (EventMeasureAlgebra.ofSet ν hB)
  have e : φ (EventMeasureAlgebra.ofSet μ a.rep_measurable) = EventMeasureAlgebra.ofSet ν hB := by
    have e' : EventMeasureAlgebra.ofSet μ a.rep_measurable = a := Subtype.ext a.rep_restrict.symm
    rw [e']; exact φ.apply_symm_apply _
  rw [heF]
  have e₁ := pushAlongEventAlgebra_restrict_le φ hθ a.rep_measurable hB e (c : ℝ≥0∞)
  change u.restrict B ≤ (c : ℝ≥0∞) • m ↔ _
  rw [← e₁,h a.rep B a.rep_measurable hB e c hc]
  have hl := withDensity_restrict_le_smul_iff (m := ν) (f := g) (Measure.measurable_rnDeriv _ _) hB (c : ℝ≥0∞) ENNReal.coe_ne_top
  have hr := withDensity_restrict_le_smul_iff (m := m) (f := g) (Measure.measurable_rnDeriv _ _) hB (c : ℝ≥0∞) ENNReal.coe_ne_top
  rw [heG] at hl
  exact hl.trans (Iff.trans ⟨fun ha => ha.filter_mono hmν.ae_le,fun ha => ha.filter_mono hνm.ae_le⟩ hr.symm)

#print axioms pushAlongEventAlgebra_changeOfLaw
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S → X} (hp : Measurable p) {q : Ω → Z} (hq : Measurable q)
variable {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable (hP : ∀ y, (P y).map p=μ) (hQ : ∀ y, (T y).map q=ν)

theorem withDensity_mono_source_exact {θ η : Measure Ω} (h : θ≤η) (f : Ω→ℝ≥0∞) :
    θ.withDensity f ≤ η.withDensity f := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [withDensity_apply f hB,withDensity_apply f hB]
  exact lintegral_mono' (Measure.restrict_mono subset_rfl h) le_rfl

theorem withDensity_preserves_positive_difference (u v : Measure Ω)
    [IsFiniteMeasure u] [IsFiniteMeasure v] (g : Ω → ℝ≥0∞)
    [IsFiniteMeasure (u.withDensity g)] [IsFiniteMeasure (v.withDensity g)] :
    (u-v).withDensity g = u.withDensity g-v.withDensity g := by
  let w := u⊓v
  let a := u-w
  let b := v-w
  have ha : a+w=u := Measure.sub_add_cancel_of_le inf_le_left
  have hb : b+w=v := Measure.sub_add_cancel_of_le inf_le_right
  have hab : a ⟂ₘ b := finite_measure_meet_residuals_singular u v
  have e₁ : u-v=a := by
    have h : u.toSignedMeasure-v.toSignedMeasure = a.toSignedMeasure-b.toSignedMeasure := by
      rw [← finite_signed_conversion_congr ha,← finite_signed_conversion_congr hb,
        Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
      abel
    have hp := jordan_pos_of_singular_difference hab
    rw [← h,Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart] at hp
    exact hp
  have eₐ := congrArg (fun s : Measure Ω => s.withDensity g) ha
  have eᵦ := congrArg (fun s : Measure Ω => s.withDensity g) hb
  rw [withDensity_add_measure] at eₐ eᵦ
  haveI : IsFiniteMeasure (a.withDensity g) := isFiniteMeasure_of_le (u.withDensity g)
    (withDensity_mono_source_exact Measure.sub_le g)
  haveI : IsFiniteMeasure (b.withDensity g) := isFiniteMeasure_of_le (v.withDensity g)
    (withDensity_mono_source_exact Measure.sub_le g)
  haveI : IsFiniteMeasure (w.withDensity g) := isFiniteMeasure_of_le (u.withDensity g)
    (withDensity_mono_source_exact inf_le_left g)
  have e₂ : (u.withDensity g).toSignedMeasure-(v.withDensity g).toSignedMeasure =
      (a.withDensity g).toSignedMeasure-(b.withDensity g).toSignedMeasure := by
    rw [← finite_signed_conversion_congr eₐ,← finite_signed_conversion_congr eᵦ,
      Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
    abel
  have e₃ := jordan_pos_of_singular_difference
    (hab.mono_ac (withDensity_absolutelyContinuous _ g) (withDensity_absolutelyContinuous _ g))
  rw [← e₂,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart] at e₃
  rw [e₁,e₃]

include hp hq hP hQ in
theorem affineLift_changeOfLaw_isometric [Nonempty Y]
    (hFull : GeneratedCompleteLiftFamily P p μ) (hFull' : GeneratedCompleteLiftFamily T q ν)
    (t : signedLiftSet P ≃ signedLiftSet T) (ht : IsAffineEquivOn (signedLiftSet_convex hp hP hFull) t)
    (hrow : ∀ j : Y, t (signedLiftMember P j)=signedLiftMember T j)
    (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (hφ : ∀ a, EventCutMatch P T p q a (φ a)) :
    let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
    let J := m.rnDeriv ν
    let U := fun x => (T x).withDensity (J∘q)
    (∀ x, (U x).map q=m) ∧
    (∀ x, U x univ=P x univ) ∧
    ∀ x y, overlapDistance (U x) (U y)=overlapDistance (P x) (P y) := by
  intro m J U
  have hJ := pushBaseAlongEventAlgebra_J φ
  have hJm : ν.withDensity J = m := hJ.1
  have hMeas : Measurable J := Measure.measurable_rnDeriv _ _
  have hUm (x : Y) : (U x).map q=m := by
    change ((T x).withDensity (J∘q)).map q=m
    rw [map_withDensity_pullback_exact hq _ hMeas,hQ,hJm]
  have hMass (x : Y) : U x univ=P x univ := by
    calc
      _ = ((U x).map q) univ := by rw [Measure.map_apply hq MeasurableSet.univ,preimage_univ]
      _ = μ univ := (congrArg (fun a : Measure Z => a univ) (hUm x)).trans
        (pushAlongEventAlgebra_univ φ _)
      _ = _ := (domination_liftMass P hp μ hP x).symm
  haveI : ∀ x, IsFiniteMeasure (U x) := fun x => ⟨by rw [hMass]; exact measure_lt_top _ _⟩
  refine ⟨hUm,hMass,?_⟩
  intro x y
  let a := (P x-P y).map p
  let b := (T x-T y).map q
  have ha : a≤μ := (Measure.map_mono Measure.sub_le hp).trans_eq (hP x)
  have hb : b≤ν := (Measure.map_mono Measure.sub_le hq).trans_eq (hQ x)
  have haa : a≪μ := Measure.absolutelyContinuous_of_le ha
  have hbb : b≪ν := Measure.absolutelyContinuous_of_le hb
  have hChange := pushAlongEventAlgebra_changeOfLaw φ haa hbb hb (by
    intro A B hA hB e c hc
    have hMatch := (eventCutMatch_ofSet hp hq hP hQ hA hB).mp (e ▸ hφ (EventMeasureAlgebra.ofSet μ hA))
    have hTh := affineLift_matched_cut_overlap_thresholds hp hq hP hQ hFull hFull' t ht hrow hA hB hMatch hc x y
    rw [Measure.toJordanDecomposition_toSignedMeasure_sub,Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart] at hTh
    exact hTh)
  have hMap : (U x-U y).map q = b.withDensity J := by
    have e := withDensity_preserves_positive_difference (T x) (T y) (J∘q)
    change (T x-T y).withDensity (J∘q) = U x-U y at e
    rw [← e,map_withDensity_pullback_exact hq _ hMeas]
  have hMassDiff : (U x-U y) univ = (P x-P y) univ := by
    calc
      _ = ((U x-U y).map q) univ := by rw [Measure.map_apply hq MeasurableSet.univ,preimage_univ]
      _ = pushAlongEventAlgebra φ haa univ := by rw [hMap,← hChange]
      _ = a univ := pushAlongEventAlgebra_univ φ _
      _ = _ := by dsimp [a]; rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ]
  rw [overlapDistance_eq_sub_mass,overlapDistance_eq_sub_mass,hMassDiff]

#print axioms affineLift_changeOfLaw_isometric
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {Ω Z Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
variable {T : Y → Measure Ω} [∀ j, IsFiniteMeasure (T j)]
variable {q : Ω → Z} (hq : Measurable q) {ν : Measure Z} [IsFiniteMeasure ν]
variable (hQ : ∀ y, (T y).map q=ν)
variable {J : Z → ℝ≥0∞} (hJ : Measurable J) (hJbounds : ∀ᵐ z ∂ν, 0<J z ∧ J z<⊤)

@[expose] def baseReweightedFamily (T : Y → Measure Ω) (q : Ω→Z) (J : Z→ℝ≥0∞) :
    Y → Measure Ω := fun y => (T y).withDensity (J∘q)

include hq hJ hQ in
theorem baseReweightedFamily_marginal :
    ∀ y, (baseReweightedFamily T q J y).map q = ν.withDensity J := by
  intro y
  rw [baseReweightedFamily,map_withDensity_pullback_exact hq _ hJ,hQ]

include hq hJ hQ hJbounds in
theorem baseReweightedFamily_row_equivalent (y : Y) :
    baseReweightedFamily T q J y ≪ T y ∧ T y ≪ baseReweightedFamily T q J y := by
  refine ⟨withDensity_absolutelyContinuous _ _,?_⟩
  have hJbounds' : ∀ᵐ z ∂(T y).map q, 0<J z ∧ J z<⊤ := by rwa [hQ]
  have h' := ae_of_ae_map hq.aemeasurable hJbounds'
  have he := withDensity_inv_same (μ := T y) (hJ.comp hq)
    (h'.mono fun _ e => ne_of_gt e.1) (h'.mono fun _ e => ne_of_lt e.2)
  rw [← he]
  exact withDensity_absolutelyContinuous _ _

include hq hJ hQ hJbounds in
theorem baseReweightedFamily_generated_iff (ρ : Measure Ω) :
    CountablyGeneratedAC (baseReweightedFamily T q J) ρ ↔ CountablyGeneratedAC T ρ := by
  refine ⟨?_,?_⟩
  · exact fun h => h.of_generators (fun i =>
      (CountablyGeneratedAC.generator T i).trans_ac (baseReweightedFamily_row_equivalent hq hQ hJ hJbounds i).1)
  · exact fun h => h.of_generators (fun i =>
      (CountablyGeneratedAC.generator (baseReweightedFamily T q J) i).trans_ac
      (baseReweightedFamily_row_equivalent hq hQ hJ hJbounds i).2)

include hq hJ hQ hJbounds in
theorem baseReweightedFamily_generated_complete
    (hFull : GeneratedCompleteLiftFamily T q ν) :
    GeneratedCompleteLiftFamily (baseReweightedFamily T q J) q (ν.withDensity J) := by
  intro u hfin hu hmap
  let I : Z→ℝ≥0∞ := fun z => (J z)⁻¹
  let r := u.withDensity (I∘q)
  have hm (z : Z) : I z=(J z)⁻¹ := rfl
  have hI : Measurable I := hJ.inv
  have hR : r.map q=ν := by
    rw [map_withDensity_pullback_exact hq u hI,hmap]
    exact withDensity_inv_same hJ (hJbounds.mono fun _ h => ne_of_gt h.1) (hJbounds.mono fun _ h => ne_of_lt h.2)
  haveI : IsFiniteMeasure r := measure_solidHull_finite hq hR.le
  have hr : CountablyGeneratedAC T r :=
    ((baseReweightedFamily_generated_iff hq hQ hJ hJbounds u).mp hu).trans_ac (withDensity_absolutelyContinuous _ _)
  obtain ⟨y,hy⟩ := hFull r hr hR
  refine ⟨y,?_⟩
  change (T y).withDensity (J∘q) = u
  rw [hy]
  have hJu : ∀ᵐ z ∂u.map q, 0<J z ∧ J z<⊤ := by
    rw [hmap]
    exact hJbounds.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have hJu' := ae_of_ae_map hq.aemeasurable hJu
  have hIu : ∀ᵐ s ∂u, I (q s) ≠ 0 ∧ I (q s) ≠ ⊤ := by
    filter_upwards [hJu'] with s hs
    exact ⟨ENNReal.inv_ne_zero.mpr (ne_of_lt hs.2),ne_of_lt (ENNReal.inv_lt_top.mpr hs.1)⟩
  have h := withDensity_inv_same (μ := u) (hI.comp hq)
    (hIu.mono fun _ e => e.1) (hIu.mono fun _ e => e.2)
  simpa [r,I,Function.comp_def] using h

include hq hJ hQ hJbounds in
theorem baseReweightedFamily_signedBand_eq :
    signedGeneratedBand (baseReweightedFamily T q J) = signedGeneratedBand T := by
  apply Submodule.ext
  intro s
  exact baseReweightedFamily_generated_iff hq hQ hJ hJbounds s.totalVariation

variable {P : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)]
variable (hP : ∀ y, (P y).map q=ν)

include hq hP in
theorem fullSingular_pair_rankTwo_conull {R : Set Z}
    (hR : ObservationRankLevel P q ν {A | MeasurableSet A} 2 R)
    {i j : Y} (hs : P i ⟂ₘ P j) : ν Rᶜ=0 := by
  by_contra hn
  obtain ⟨C,hC,hjC,hiCc⟩ := hs.symm
  let E := Rᶜ
  have hE : MeasurableSet E := hR.1.compl
  let D := q ⁻¹' E
  have hD (x : Y) : ((P x).restrict D).map q = ν.restrict E := by
    rw [← Measure.restrict_map hq hE,hP]
  have hsE : RankObservedOn P q ν {A | MeasurableSet A} E 2 := by
    let K : Fin 2 → Set Ω := ![C,Cᶜ]
    refine ⟨E,subset_rfl,hE,bot_lt_iff_ne_bot.mpr hn,K,?_,?_,?_⟩
    · intro x
      fin_cases x <;> simp [K,hC,hC.compl]
    · intro x y h
      fin_cases x <;> fin_cases y <;> simp_all [K,Function.onFun] <;>
        first | exact disjoint_compl_right | exact disjoint_compl_left
    · intro x
      fin_cases x
      · refine ⟨(P i).restrict D,⟨(CountablyGeneratedAC.generator P i).mono Measure.restrict_le_self,hD i⟩,?_⟩
        have hb : ((P i).restrict D) Cᶜ ≤ (P i) Cᶜ := Measure.restrict_le_self _
        simpa [K,hiCc] using hb
      · refine ⟨(P j).restrict D,⟨(CountablyGeneratedAC.generator P j).mono Measure.restrict_le_self,hD j⟩,?_⟩
        have hb : ((P j).restrict D) C ≤ (P j) C := Measure.restrict_le_self _
        simpa [K,hjC] using hb
  have hp := (hR.2 E hE).mpr hsE
  change 0 < ν (Rᶜ ∩ R) at hp
  simp at hp

#print axioms baseReweightedFamily_generated_complete
#print axioms baseReweightedFamily_signedBand_eq
#print axioms fullSingular_pair_rankTwo_conull
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S → X} (hp : Measurable p) {q : Ω → Z} (hq : Measurable q)
variable {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]
variable (hP : ∀ y, (P y).map p=μ) (hQ : ∀ y, (T y).map q=ν)

include hp hq hP hQ in
/-- Affine reconstruction with the actual finite reweighted target
family, whose generated signed band is equal to the original target
band.  No spatial lift of the base-algebra map is assumed. -/
theorem affineLift_reweighted_lattice_reconstruction [Nonempty Y]
    (hFull : GeneratedCompleteLiftFamily P p μ) (hFull' : GeneratedCompleteLiftFamily T q ν)
    {R : ℕ→Set X} (hR : ∀ n, ObservationRankLevel P p μ {A | MeasurableSet A} n (R n)) (hR₂ : μ (R 2)ᶜ=0)
    {R' : ℕ→Set Z} (hR' : ∀ n, ObservationRankLevel T q ν {A | MeasurableSet A} n (R' n)) (hR'₂ : ν (R' 2)ᶜ=0)
    (t : signedLiftSet P ≃ signedLiftSet T) (ht : IsAffineEquivOn (signedLiftSet_convex hp hP hFull) t)
    (hrow : ∀ j : Y, t (signedLiftMember P j)=signedLiftMember T j) :
    ∃ φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν,
      (∀ a, EventCutMatch P T p q a (φ a)) ∧
      (∀ φ', (∀ a, EventCutMatch P T p q a (φ' a)) → φ'=φ) ∧
      let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
      let J := m.rnDeriv ν
      let U := baseReweightedFamily T q J
      (ν.withDensity J=m) ∧ (∀ᵐ z ∂ν, 0<J z ∧ J z<⊤) ∧
      signedGeneratedBand U=signedGeneratedBand T ∧
      (∀ j, (U j).map q=m) ∧
      (∃ hU : ∀ j, IsFiniteMeasure (U j),
        letI := hU
        ∃ E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U,
          SignedMassLeftInverse U P E.toLinearMap ∧ SignedMassLeftInverse P U E.symm.toLinearMap ∧
          (∀ z : signedGeneratedBand P, (E z).1.totalVariation univ=z.1.totalVariation univ) ∧
          (∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1) ∧
          (∀ F : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand U,
            SignedMassLeftInverse U P F → F=E.toLinearMap)) := by
  obtain ⟨φ,hφ,hφu⟩ := affineLift_baseBooleanAlgebra hp hq hP hQ hFull hFull' hR hR₂ hR' hR'₂ t ht hrow
  refine ⟨φ,hφ,hφu,?_⟩
  intro m J U
  have hJ := pushBaseAlongEventAlgebra_J φ
  have hJm : ν.withDensity J=m := hJ.1
  have hJb : ∀ᵐ z ∂ν, 0<J z ∧ J z<⊤ := hJ.2
  have hJmeas : Measurable J := Measure.measurable_rnDeriv _ _
  obtain ⟨hUmap,hUmass,hUiso⟩ := affineLift_changeOfLaw_isometric hp hq hP hQ hFull hFull' t ht hrow φ hφ
  have hU (j : Y) : IsFiniteMeasure (U j) := ⟨by
    change ((T j).withDensity (J∘q)) univ < ⊤
    rw [hUmass j]
    exact measure_lt_top _ _⟩
  letI : ∀ j, IsFiniteMeasure (U j) := hU
  have hG := baseReweightedFamily_generated_complete hq hQ hJmeas hJb hFull'
  have hG' : GeneratedCompleteLiftFamily U q m := by rwa [hJm] at hG
  have hB := baseReweightedFamily_signedBand_eq hq hQ hJmeas hJb
  obtain ⟨L,_,hL,_,_⟩ := dominationModel_exists U hq m hUmap hG'
  obtain ⟨j,k,hjk⟩ := singularRowsOnCuts_of_rank_two hq hFull' hQ hR' hR'₂ univ MeasurableSet.univ
  rw [Measure.restrict_univ,Measure.restrict_univ] at hjk
  have hUS : U j ⟂ₘ U k := hjk.mono_ac (withDensity_absolutelyContinuous _ _) (withDensity_absolutelyContinuous _ _)
  have hL₂ := fullSingular_pair_rankTwo_conull (P := U) (ν := m) hq hUmap (hL 2) hUS
  have hMM : ∀j, U j univ=P j univ := hUmass
  have hII : ∀j k, overlapDistance (U j) (U k)=overlapDistance (P j) (P k) := hUiso
  exact ⟨hJm,hJb,hB,hUmap,hU,
    metricLift_signed_lattice_reconstruction P U hp hq hP hUmap hFull hG' hR hR₂ hL hL₂ hMM hII⟩

#print axioms affineLift_reweighted_lattice_reconstruction
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]

@[expose] def signedPositiveMember (P : Y → Measure S) (u : Measure S) [IsFiniteMeasure u]
    (hu : CountablyGeneratedAC P u) : signedGeneratedBand P :=
  ⟨u.toSignedMeasure,signed_toSignedMeasure_mem P u hu⟩

theorem signedPositiveMember_nonnegative (P : Y → Measure S) (u : Measure S) [IsFiniteMeasure u]
    (hu : CountablyGeneratedAC P u) : 0≤(signedPositiveMember P u hu).1 :=
  Measure.zero_le_toSignedMeasure _

theorem orderedSignedEquiv_positive_inf_value
    (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand T)
    (hE : ∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1)
    {u v : Measure S} [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hu : CountablyGeneratedAC P u) (hv : CountablyGeneratedAC P v)
    {u' v' : Measure Ω} [IsFiniteMeasure u'] [IsFiniteMeasure v']
    (hu' : CountablyGeneratedAC T u') (hv' : CountablyGeneratedAC T v')
    (e₁ : E (signedPositiveMember P u hu)=signedPositiveMember T u' hu')
    (e₂ : E (signedPositiveMember P v hv)=signedPositiveMember T v' hv') :
    (E (signedPositiveMember P (u⊓v) (hu.mono inf_le_left))).1 = (u'⊓v').toSignedMeasure := by
  let a := signedPositiveMember P (u⊓v) (hu.mono inf_le_left)
  let b := signedPositiveMember T (u'⊓v') (hu'.mono inf_le_left)
  have ha : 0≤(E a).1 := by
    have h := (hE 0 a).mpr (Measure.zero_le_toSignedMeasure _)
    rw [map_zero] at h
    exact h
  have ha' : 0≤(E.symm b).1 := by
    apply (hE 0 (E.symm b)).mp
    rw [E.apply_symm_apply,map_zero]
    exact Measure.zero_le_toSignedMeasure _
  obtain ⟨c,hcf,hc,hec⟩ := exists_positive_measure_of_positive_signed ha
  obtain ⟨d,hdf,hd,hed⟩ := exists_positive_measure_of_positive_signed ha'
  have eu : (E a).1≤u'.toSignedMeasure := by
    change (E a).1 ≤ (signedPositiveMember T u' hu').1
    rw [← e₁]
    exact (hE _ _).mpr ((Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr inf_le_left)
  have ev : (E a).1≤v'.toSignedMeasure := by
    change (E a).1 ≤ (signedPositiveMember T v' hv').1
    rw [← e₂]
    exact (hE _ _).mpr ((Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr inf_le_right)
  have hupper : (E a).1≤b.1 := by
    rw [hec] at eu ev ⊢
    apply (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr
    exact le_inf ((Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mp eu)
      ((Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mp ev)
  have hdu : (E.symm b).1≤u.toSignedMeasure := by
    change (E.symm b).1≤(signedPositiveMember P u hu).1
    apply (hE _ _).mp
    rw [E.apply_symm_apply,e₁]
    exact (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr inf_le_left
  have hdv : (E.symm b).1≤v.toSignedMeasure := by
    change (E.symm b).1≤(signedPositiveMember P v hv).1
    apply (hE _ _).mp
    rw [E.apply_symm_apply,e₂]
    exact (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr inf_le_right
  have hda : (E.symm b).1≤a.1 := by
    rw [hed] at hdu hdv ⊢
    apply (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr
    exact le_inf ((Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mp hdu)
      ((Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mp hdv)
  have := (hE _ _).mpr hda
  rw [E.apply_symm_apply] at this
  exact le_antisymm hupper this

variable {p : S → X} (hp : Measurable p) {q : Ω → Z} (hq : Measurable q)
variable {μ : Measure X} [IsFiniteMeasure μ] (hP : ∀ y, (P y).map p=μ)

include hp hP in
/-- Indicator case of the actual reconstruction formula. It uses two
physical fillings with singular backs, and the recovered lattice meet. -/
theorem orderedSignedEquiv_matched_indicators
    (hFull : GeneratedCompleteLiftFamily P p μ)
    (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand T)
    (hE : ∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1)
    (hRow : ∀ i, E (signedPhysicalRow P i)=signedPhysicalRow T i)
    {i j : Y} (hS : P i ⟂ₘ P j) (hT : T i ⟂ₘ T j)
    {A : Set X} {B : Set Z} (hA : MeasurableSet A)
    (hMatch : ∀ x y w, P w=physicalPaste P p A x y → T w=physicalPaste T q B x y) (x : Y) :
    (E (signedPositiveMember P ((P x).restrict (p ⁻¹' A))
        ((CountablyGeneratedAC.generator P x).mono Measure.restrict_le_self))).1 =
      ((T x).restrict (q ⁻¹' B)).toSignedMeasure := by
  obtain ⟨u,hu⟩ := physicalPaste_exists hp hP hFull hA x i
  obtain ⟨v,hv⟩ := physicalPaste_exists hp hP hFull hA x j
  have hu' := hMatch x i u hu
  have hv' := hMatch x j v hv
  have e : P u⊓P v=(P x).restrict (p ⁻¹' A) := by
    rw [hu,hv]
    exact finite_measure_common_inf_of_singular _ _ _
      (hS.mono Measure.restrict_le_self Measure.restrict_le_self)
  have e' : T u⊓T v=(T x).restrict (q ⁻¹' B) := by
    rw [hu',hv']
    exact finite_measure_common_inf_of_singular _ _ _
      (hT.mono Measure.restrict_le_self Measure.restrict_le_self)
  have he := orderedSignedEquiv_positive_inf_value E hE
    (CountablyGeneratedAC.generator P u) (CountablyGeneratedAC.generator P v)
    (CountablyGeneratedAC.generator T u) (CountablyGeneratedAC.generator T v) (hRow u) (hRow v)
  have e₀ : signedPositiveMember P (P u⊓P v) ((CountablyGeneratedAC.generator P u).mono inf_le_left) =
      signedPositiveMember P ((P x).restrict (p ⁻¹' A))
        ((CountablyGeneratedAC.generator P x).mono Measure.restrict_le_self) :=
    Subtype.ext (finite_signed_conversion_congr e)
  rw [e₀,finite_signed_conversion_congr e'] at he
  exact he

variable {J : Z → ℝ≥0∞} (hJ : Measurable J)

include hq hJ in
theorem physicalCutMatch_reweighted_forward {A : Set X} {B : Set Z}
    (hB : MeasurableSet B) (h : PhysicalCutMatch P T p q A B) :
    ∀ x y w, P w=physicalPaste P p A x y →
      baseReweightedFamily T q J w = physicalPaste (baseReweightedFamily T q J) q B x y := by
  intro x y w hw
  have ht := (h x y w).mp hw
  change (T w).withDensity (J∘q) =
    ((T x).withDensity (J∘q)).restrict (q ⁻¹' B) +
      ((T y).withDensity (J∘q)).restrict (q ⁻¹' B)ᶜ
  rw [ht,physicalPaste,withDensity_add_measure,restrict_withDensity (hq hB),restrict_withDensity (hq hB).compl]

#print axioms orderedSignedEquiv_matched_indicators
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option linter.style.haveILetI false
variable {Ω : Type*} [MeasurableSpace Ω]

theorem rnDeriv_le_of_le_finite {l r τ : Measure Ω} [IsFiniteMeasure l] [IsFiniteMeasure r] [IsFiniteMeasure τ]
    (h : l≤r) : l.rnDeriv τ ≤ᵐ[τ] r.rnDeriv τ := by
  let d := r-l
  haveI : IsFiniteMeasure d := isFiniteMeasure_of_le r Measure.sub_le
  have e := Measure.rnDeriv_add d l τ
  rw [Measure.sub_add_cancel_of_le h] at e
  exact e.mono (fun _ hx => hx.symm ▸ le_add_self)

theorem withDensity_le_of_level_cuts {τ β : Measure Ω} [IsFiniteMeasure τ] [IsFiniteMeasure β]
    {g : Ω → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ c : ℝ≥0, (c : ℝ≥0∞) • τ.restrict {x | (c : ℝ≥0∞)≤g x} ≤ β) :
    τ.withDensity g≤β := by
  have e (c : ℝ≥0) : ∀ᵐ x ∂τ, (c : ℝ≥0∞)≤g x → (c : ℝ≥0∞)≤β.rnDeriv τ x := by
    let A := {x | (c : ℝ≥0∞)≤g x}
    have hA : MeasurableSet A := measurableSet_le measurable_const hg
    let f := A.indicator (fun _ => (c : ℝ≥0∞))
    have hfm : Measurable f := measurable_const.indicator hA
    have hEq : τ.withDensity f = (c : ℝ≥0∞) • τ.restrict A := by
      rw [withDensity_indicator hA,withDensity_const]
    haveI : IsFiniteMeasure (τ.withDensity f) := by
      rw [hEq]
      exact ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
    have hLe : τ.withDensity f≤β := hEq.symm ▸ h c
    filter_upwards [rnDeriv_le_of_le_finite (τ := τ) hLe,Measure.rnDeriv_withDensity τ hfm] with x hx hx'
    intro hxA
    have hz : f x = (c : ℝ≥0∞) := indicator_of_mem (show x ∈ A from hxA) _
    rwa [hx',hz] at hx
  have e' (r : ℚ) := e (r : ℝ).toNNReal
  refine (withDensity_mono ?_).trans (Measure.withDensity_rnDeriv_le _ _)
  filter_upwards [ae_all_iff.mpr e'] with x hx
  by_contra! h'
  obtain ⟨r,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h'
  exact (not_le_of_gt h₁) (hx r h₂.le)

theorem restricted_smul_withDensity_le {τ : Measure Ω} {B : Set Ω} (hB : MeasurableSet B)
    {g : Ω→ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x∈B, c≤g x) :
    c • τ.restrict B ≤ τ.withDensity g := by
  rw [← withDensity_const,← withDensity_indicator hB]
  apply withDensity_mono
  exact Eventually.of_forall (fun x => by
    by_cases hx : x∈B
    · simpa [hx] using h x hx
    · simp [hx])

#print axioms withDensity_le_of_level_cuts
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]

theorem lower_base_density_pullback {p : S→X} (hp : Measurable p) (ρ : Measure S) [IsFiniteMeasure ρ]
    (μ : Measure X) [IsFiniteMeasure μ] (hρ : ρ.map p=μ) {f : X→ℝ≥0∞} (hf : Measurable f)
    [IsFiniteMeasure (μ.withDensity f)] {A : Set X} (hA : MeasurableSet A)
    (c : ℝ≥0) (h : (c : ℝ≥0∞) • μ.restrict A ≤ μ.withDensity f) :
    (c : ℝ≥0∞) • ρ.restrict (p ⁻¹' A) ≤ ρ.withDensity (f∘p) := by
  let g := A.indicator (fun _ => (c : ℝ≥0∞))
  have em : μ.withDensity g=(c : ℝ≥0∞) • μ.restrict A := by
    rw [withDensity_indicator hA,withDensity_const]
  haveI : IsFiniteMeasure (μ.withDensity g) := isFiniteMeasure_of_le (μ.withDensity f) (em.symm ▸ h)
  have hgf := withDensity_le_reflect (measurable_const.indicator hA) hf (em.symm ▸ h)
  have ep : ρ.withDensity (g∘p)=(c : ℝ≥0∞) • ρ.restrict (p ⁻¹' A) := by
    have e : g∘p = (p ⁻¹' A).indicator (fun _ => (c : ℝ≥0∞)) := by
      funext x
      rfl
    rw [e,withDensity_indicator (hp hA),withDensity_const]
  rw [← ep]
  apply withDensity_mono
  change ∀ᵐ x ∂ρ, g (p x) ≤ f (p x)
  have h' : ∀ᵐ x ∂ρ.map p, g x ≤ f x := by rwa [hρ]
  exact ae_of_ae_map hp.aemeasurable h'

variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S → X} (hp : Measurable p) {q : Ω → Z} (hq : Measurable q)
variable {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]

include hp hq in
/-- All nonnegative integrable scalar weights, transported along the
actual base measure algebra. This is the nonnegative part of (11.5),
not merely the indicator/simple case. -/
theorem orderedSignedEquiv_weighted_positive_row
    (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand T)
    (hE : ∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1)
    (hEmass : ∀ a : signedGeneratedBand P, (E a).1 univ=a.1 univ)
    (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (x : Y) (hx : (P x).map p=μ)
    (hx' : (T x).map q=pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ))
    (hInd : ∀ (A : Set X) (B : Set Z) (hA : MeasurableSet A) (hB : MeasurableSet B),
      φ (EventMeasureAlgebra.ofSet μ hA)=EventMeasureAlgebra.ofSet ν hB →
      (E (signedPositiveMember P ((P x).restrict (p ⁻¹' A))
        ((CountablyGeneratedAC.generator P x).mono Measure.restrict_le_self))).1 =
      ((T x).restrict (q ⁻¹' B)).toSignedMeasure)
    (f : X→ℝ≥0∞) (hf : Measurable f) [IsFiniteMeasure (μ.withDensity f)] :
    let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
    let δ := pushAlongEventAlgebra φ (withDensity_absolutelyContinuous μ f)
    let g := δ.rnDeriv m
    let α := (P x).withDensity (f∘p)
    let β := (T x).withDensity (g∘q)
    ∃ (hα : IsFiniteMeasure α) (hβ : IsFiniteMeasure β),
      letI := hα
      letI := hβ
      (E (signedPositiveMember P α
        ((CountablyGeneratedAC.generator P x).trans_ac (withDensity_absolutelyContinuous _ _)))).1 =
      β.toSignedMeasure := by
  intro m δ g α β
  let θ := μ.withDensity f
  have hθ : θ≪μ := withDensity_absolutelyContinuous _ _
  have hδm : δ≪m := (pushAlongEventAlgebra_AC φ hθ).trans (pushBaseAlongEventAlgebra_reverse_AC φ)
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have hgE : m.withDensity g=δ := Measure.withDensity_rnDeriv_eq _ _ hδm
  have hmapα : α.map p=θ := by
    change ((P x).withDensity (f∘p)).map p=_
    rw [map_withDensity_pullback_exact hp _ hf,hx]
  have hmapβ : β.map q=δ := by
    change ((T x).withDensity (g∘q)).map q=_
    rw [map_withDensity_pullback_exact hq _ hg,hx',hgE]
  letI : IsFiniteMeasure α := measure_solidHull_finite hp hmapα.le
  letI : IsFiniteMeasure β := measure_solidHull_finite hq hmapβ.le
  refine ⟨inferInstance,inferInstance,?_⟩
  let v := signedPositiveMember P α
    ((CountablyGeneratedAC.generator P x).trans_ac (withDensity_absolutelyContinuous _ _))
  have hv : 0≤(E v).1 := by
    have h := (hE 0 v).mpr (Measure.zero_le_toSignedMeasure _)
    rw [map_zero] at h
    exact h
  obtain ⟨b,hbf,hb,hbE⟩ := exists_positive_measure_of_positive_signed hv
  letI := hbf
  have hL (c : ℝ≥0) : (c : ℝ≥0∞) • (T x).restrict {s | (c : ℝ≥0∞)≤g (q s)} ≤ b := by
    let B := {z | (c : ℝ≥0∞)≤g z}
    have hB : MeasurableSet B := measurableSet_le measurable_const hg
    let a := φ.symm (EventMeasureAlgebra.ofSet ν hB)
    let A := a.rep
    have hA : MeasurableSet A := a.rep_measurable
    have e : φ (EventMeasureAlgebra.ofSet μ hA) = EventMeasureAlgebra.ofSet ν hB := by
      have e' : EventMeasureAlgebra.ofSet μ hA=a := Subtype.ext a.rep_restrict.symm
      rw [e']; exact φ.apply_symm_apply _
    have hLow : (c : ℝ≥0∞) • m.restrict B ≤ δ := by
      rw [← hgE]
      exact restricted_smul_withDensity_le hB (fun z hz => hz)
    have hAA : μ.restrict A ≪ μ := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    have hLow' : (c : ℝ≥0∞) • μ.restrict A ≤ θ := by
      apply (pushAlongEventAlgebra_le_iff φ (Measure.smul_absolutelyContinuous.trans hAA) hθ).mp
      rw [pushAlongEventAlgebra_smul φ hAA,pushAlongEventAlgebra_restrict φ Measure.AbsolutelyContinuous.rfl hA hB e]
      exact hLow
    have hStart := lower_base_density_pullback hp (P x) μ hx hf hA c hLow'
    let w := signedPositiveMember P ((P x).restrict (p ⁻¹' A))
      ((CountablyGeneratedAC.generator P x).mono Measure.restrict_le_self)
    have hw : (c • w).1 ≤ v.1 := by
      change c • ((P x).restrict (p ⁻¹' A)).toSignedMeasure ≤ α.toSignedMeasure
      rw [← Measure.toSignedMeasure_smul]
      exact (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr hStart
    have hWt := (hE (c • w) v).mpr hw
    have hmul : E (c • w) = c • E w := by
      change E.toLinearMap ((c : ℝ) • w) = (c : ℝ) • E.toLinearMap w
      exact map_smul E.toLinearMap (c : ℝ) w
    rw [hmul] at hWt
    change c • (E w).1 ≤ (E v).1 at hWt
    have hi := hInd A B hA hB e
    change (E w).1 = _ at hi
    rw [hi,← Measure.toSignedMeasure_smul,hbE] at hWt
    change (c : ℝ≥0∞) • (T x).restrict (q ⁻¹' B) ≤ b
    rw [← ENNReal.smul_def]
    exact (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mp hWt
  have hbβ : β≤b := withDensity_le_of_level_cuts (hg.comp hq) hL
  have hbMass : b univ=α univ := by
    have hm₀ := hEmass v
    rw [hbE,Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      show v.1 = α.toSignedMeasure from rfl,Measure.toSignedMeasure_apply_measurable MeasurableSet.univ] at hm₀
    exact (measureReal_eq_measureReal_iff).mp hm₀
  have eβ : β univ=α univ := by
    calc
      _ = (β.map q) univ := by rw [Measure.map_apply hq MeasurableSet.univ,preimage_univ]
      _ = δ univ := congrArg (fun m : Measure Z => m univ) hmapβ
      _ = θ univ := pushAlongEventAlgebra_univ φ hθ
      _ = (α.map p) univ := (congrArg (fun m : Measure X => m univ) hmapα).symm
      _ = _ := by rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ]
  have he : β=b := Measure.eq_of_le_of_measure_univ_eq hbβ (eβ.trans hbMass.symm)
  exact (congrArg Subtype.val hbE).trans (finite_signed_conversion_congr he.symm)

#print axioms orderedSignedEquiv_weighted_positive_row
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S → X} (hp : Measurable p) {q : Ω → Z} (hq : Measurable q)
variable {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]

theorem isFiniteMeasure_of_integrable_absolute_part (a : X→ℝ) (ha : Integrable a μ) :
    IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (a x))) ∧
      IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (-a x))) := by
  have h := (hasFiniteIntegral_iff_norm a).mp ha.hasFiniteIntegral
  constructor
  · refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs];exact le_abs_self _)).trans_lt h
  · refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs];exact neg_le_abs _)).trans_lt h

/-- Full signed L¹-weight formula. Transport the positive and negative
base measures along the complete event-algebra isomorphism, then take
their RN densities on the physically transported base. -/
def LiftWeightFormula
    (P : Y → Measure S) (T : Y → Measure Ω) [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
    (p : S→X) (q : Ω→Z)
    (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand T) : Prop :=
  ∀ (x : Y) (a : X→ℝ), Measurable a → Integrable a μ →
    let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
    let fp (z : X) := ENNReal.ofReal (a z)
    let fn (z : X) := ENNReal.ofReal (-a z)
    let gp := (pushAlongEventAlgebra φ (withDensity_absolutelyContinuous μ fp)).rnDeriv m
    let gn := (pushAlongEventAlgebra φ (withDensity_absolutelyContinuous μ fn)).rnDeriv m
    let ap := (P x).withDensity (fp∘p)
    let an := (P x).withDensity (fn∘p)
    let bp := (T x).withDensity (gp∘q)
    let bn := (T x).withDensity (gn∘q)
    ∃ (hap : IsFiniteMeasure ap) (han : IsFiniteMeasure an)
      (hbp : IsFiniteMeasure bp) (hbn : IsFiniteMeasure bn),
      letI := hap
      letI := han
      letI := hbp
      letI := hbn
      (E (signedPositiveMember P ap
          ((CountablyGeneratedAC.generator P x).trans_ac (withDensity_absolutelyContinuous _ _)) -
        signedPositiveMember P an
          ((CountablyGeneratedAC.generator P x).trans_ac (withDensity_absolutelyContinuous _ _)))).1 =
        bp.toSignedMeasure-bn.toSignedMeasure

include hp hq in
theorem orderedSignedEquiv_weighted_L1_rows
    (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand T)
    (hE : ∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1)
    (hEmass : ∀ a : signedGeneratedBand P, (E a).1 univ=a.1 univ)
    (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (hx : ∀ x, (P x).map p=μ)
    (hx' : ∀ x, (T x).map q=pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ))
    (hInd : ∀ (A : Set X) (B : Set Z) (hA : MeasurableSet A) (hB : MeasurableSet B),
      φ (EventMeasureAlgebra.ofSet μ hA)=EventMeasureAlgebra.ofSet ν hB →
      ∀ x, (E (signedPositiveMember P ((P x).restrict (p ⁻¹' A))
        ((CountablyGeneratedAC.generator P x).mono Measure.restrict_le_self))).1 =
      ((T x).restrict (q ⁻¹' B)).toSignedMeasure) :
    LiftWeightFormula P T p q φ E := by
  intro x a ha hI m fp fn gp gn ap an bp bn
  have hF := isFiniteMeasure_of_integrable_absolute_part a hI
  letI : IsFiniteMeasure (μ.withDensity fp) := hF.1
  letI : IsFiniteMeasure (μ.withDensity fn) := hF.2
  obtain ⟨hap,hbp,ep⟩ := orderedSignedEquiv_weighted_positive_row hp hq E hE hEmass φ x (hx x) (hx' x)
    (fun A B hA hB e => hInd A B hA hB e x) fp ha.ennreal_ofReal
  obtain ⟨han,hbn,en⟩ := orderedSignedEquiv_weighted_positive_row hp hq E hE hEmass φ x (hx x) (hx' x)
    (fun A B hA hB e => hInd A B hA hB e x) fn ha.neg.ennreal_ofReal
  refine ⟨hap,han,hbp,hbn,?_⟩
  let u := signedPositiveMember P ap
    ((CountablyGeneratedAC.generator P x).trans_ac (withDensity_absolutelyContinuous _ _))
  let v := signedPositiveMember P an
    ((CountablyGeneratedAC.generator P x).trans_ac (withDensity_absolutelyContinuous _ _))
  change (E (u-v)).1 = _
  have e : E (u-v) = E u-E v := map_sub E.toLinearMap _ _
  exact (congrArg Subtype.val e).trans (congrArg₂ (·-·) ep en)

#print axioms orderedSignedEquiv_weighted_L1_rows
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S → X} (hp : Measurable p) {q : Ω → Z} (hq : Measurable q)
variable {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Z} [IsFiniteMeasure ν]

theorem orderedSignedEquiv_preserves_singular_rows
    (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand T)
    (hE : ∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1)
    (hrow : ∀ i, E (signedPhysicalRow P i)=signedPhysicalRow T i)
    {i j : Y} (hs : P i ⟂ₘ P j) : T i ⟂ₘ T j := by
  have hzero : P i⊓P j=0 := (Measure.mutuallySingular_iff_disjoint.mp hs).eq_bot
  have eg := orderedSignedEquiv_positive_inf_value E hE
    (CountablyGeneratedAC.generator P i) (CountablyGeneratedAC.generator P j)
    (CountablyGeneratedAC.generator T i) (CountablyGeneratedAC.generator T j) (hrow i) (hrow j)
  have es : signedPositiveMember P (P i⊓P j)
      ((CountablyGeneratedAC.generator P i).mono inf_le_left) = 0 := by
    apply Subtype.ext
    change (P i⊓P j).toSignedMeasure = _
    have e : (P i⊓P j).toSignedMeasure = (0 : Measure S).toSignedMeasure :=
      Measure.toSignedMeasure_congr (ν := (0 : Measure S)) hzero
    exact e.trans Measure.toSignedMeasure_zero
  rw [es,map_zero] at eg
  have e : (T i⊓T j).toSignedMeasure = (0 : Measure Ω).toSignedMeasure := eg.symm.trans
    Measure.toSignedMeasure_zero.symm
  have he : T i⊓T j=(0 : Measure Ω) := measure_of_toSigned_eq _ (0 : Measure Ω) e
  exact Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff.mpr he)

variable (hP : ∀ y, (P y).map p=μ) (hQ : ∀ y, (T y).map q=ν)

include hp hq hP hQ in
theorem affineLift_reconstruction_with_weighted_formula [Nonempty Y]
    (hFull : GeneratedCompleteLiftFamily P p μ) (hFull' : GeneratedCompleteLiftFamily T q ν)
    {R : ℕ→Set X} (hR : ∀ n, ObservationRankLevel P p μ {A | MeasurableSet A} n (R n)) (hR₂ : μ (R 2)ᶜ=0)
    {R' : ℕ→Set Z} (hR' : ∀ n, ObservationRankLevel T q ν {A | MeasurableSet A} n (R' n)) (hR'₂ : ν (R' 2)ᶜ=0)
    (t : signedLiftSet P ≃ signedLiftSet T) (ht : IsAffineEquivOn (signedLiftSet_convex hp hP hFull) t)
    (hrow : ∀ j : Y, t (signedLiftMember P j)=signedLiftMember T j) :
    ∃ φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν,
      (∀ a, EventCutMatch P T p q a (φ a)) ∧
      (∀ φ', (∀ a, EventCutMatch P T p q a (φ' a)) → φ'=φ) ∧
      let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
      let J := m.rnDeriv ν
      let U := baseReweightedFamily T q J
      (ν.withDensity J=m) ∧ (∀ᵐ z ∂ν, 0<J z ∧ J z<⊤) ∧
      signedGeneratedBand U=signedGeneratedBand T ∧
      (∀ j, (U j).map q=m) ∧
      (∃ hU : ∀ j, IsFiniteMeasure (U j),
        letI := hU
        ∃ E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U,
          SignedMassLeftInverse U P E.toLinearMap ∧ SignedMassLeftInverse P U E.symm.toLinearMap ∧
          (∀ z : signedGeneratedBand P, (E z).1.totalVariation univ=z.1.totalVariation univ) ∧
          (∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1) ∧
          (∀ F : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand U,
            SignedMassLeftInverse U P F → F=E.toLinearMap) ∧
          LiftWeightFormula P U p q φ E) := by
  obtain ⟨φ,hφ,hφu,hJ,hJb,hB,hUmap,hU,E,hE,hi,hTV,hO,hUniq⟩ :=
    affineLift_reweighted_lattice_reconstruction hp hq hP hQ hFull hFull' hR hR₂ hR' hR'₂ t ht hrow
  refine ⟨φ,hφ,hφu,hJ,hJb,hB,hUmap,hU,E,hE,hi,hTV,hO,hUniq,?_⟩
  let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
  let J := m.rnDeriv ν
  let U := baseReweightedFamily T q J
  letI : ∀ i, IsFiniteMeasure (U i) := hU
  change LiftWeightFormula P U p q φ E
  have hEx := hE.row_subtype U P
  apply orderedSignedEquiv_weighted_L1_rows hp hq E hO hE.mass φ hP hUmap
  intro A B hA hB e x
  have hMatch := (eventCutMatch_ofSet hp hq hP hQ hA hB).mp (e ▸ hφ (EventMeasureAlgebra.ofSet μ hA))
  have hM := physicalCutMatch_reweighted_forward hq (J := J) (Measure.measurable_rnDeriv _ _) hB hMatch
  obtain ⟨i,j,hS⟩ := singularRowsOnCuts_of_rank_two hp hFull hP hR hR₂ univ MeasurableSet.univ
  rw [Measure.restrict_univ,Measure.restrict_univ] at hS
  have hT : U i ⟂ₘ U j := orderedSignedEquiv_preserves_singular_rows E hO hEx hS
  exact orderedSignedEquiv_matched_indicators hp hP hFull E hO hEx hS hT hA hM x

include hp hq hP hQ in
theorem metricLift_reconstruction_with_weighted_formula [Nonempty Y]
    (hFull : GeneratedCompleteLiftFamily P p μ) (hFull' : GeneratedCompleteLiftFamily T q ν)
    {R : ℕ→Set X} (hR : ∀ n, ObservationRankLevel P p μ {A | MeasurableSet A} n (R n)) (hR₂ : μ (R 2)ᶜ=0)
    {R' : ℕ→Set Z} (hR' : ∀ n, ObservationRankLevel T q ν {A | MeasurableSet A} n (R' n)) (hR'₂ : ν (R' 2)ᶜ=0)
    (hMass : ∀ y, T y univ=P y univ)
    (hIso : ∀ y z, overlapDistance (T y) (T z)=overlapDistance (P y) (P z)) :
    ∃ φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν,
      (∀ a, EventCutMatch P T p q a (φ a)) ∧
      (∀ a, (φ a).1 univ=a.1 univ) ∧
      (∀ φ', (∀ a, EventCutMatch P T p q a (φ' a)) → (∀ a, (φ' a).1 univ=a.1 univ) → φ'=φ) ∧
      pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)=ν ∧
      ∃ E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand T,
        SignedMassLeftInverse T P E.toLinearMap ∧ SignedMassLeftInverse P T E.symm.toLinearMap ∧
        (∀ z : signedGeneratedBand P, (E z).1.totalVariation univ=z.1.totalVariation univ) ∧
        (∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1) ∧
        (∀ F : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand T,
          SignedMassLeftInverse T P F → F=E.toLinearMap) ∧
        LiftWeightFormula P T p q φ E := by
  obtain ⟨φ,⟨hφ,hφm⟩,hφu⟩ := metricLift_baseMeasureAlgebra hp hq hP hQ hFull hFull' hR hR₂ hR' hR'₂ hIso
  obtain ⟨E,hE,hi,hTV,hO,hU⟩ := metricLift_signed_lattice_reconstruction P T hp hq hP hQ hFull hFull' hR hR₂ hR' hR'₂ hMass hIso
  have hm : pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)=ν := by
    ext B hB
    let a := φ.symm (EventMeasureAlgebra.ofSet ν hB)
    change _ = ν B
    rw [pushAlongEventAlgebra_apply _ _ hB]
    have e := hφm a
    change (φ (φ.symm (EventMeasureAlgebra.ofSet ν hB))).1 univ = _ at e
    rw [φ.apply_symm_apply,a.rep_restrict,Measure.restrict_apply MeasurableSet.univ,univ_inter] at e
    change (ν.restrict B) univ = μ a.rep at e
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at e
    exact e.symm
  refine ⟨φ,hφ,hφm,fun f hf hfm => hφu f ⟨hf,hfm⟩,hm,E,hE,hi,hTV,hO,hU,?_⟩
  have hRows := hE.row_subtype T P
  apply orderedSignedEquiv_weighted_L1_rows hp hq E hO hE.mass φ hP (fun x => (hQ x).trans hm.symm)
  intro A B hA hB e x
  have hMatch := (eventCutMatch_ofSet hp hq hP hQ hA hB).mp (e ▸ hφ (EventMeasureAlgebra.ofSet μ hA))
  obtain ⟨i,j,hS⟩ := singularRowsOnCuts_of_rank_two hp hFull hP hR hR₂ univ MeasurableSet.univ
  rw [Measure.restrict_univ,Measure.restrict_univ] at hS
  have hT : T i ⟂ₘ T j := orderedSignedEquiv_preserves_singular_rows E hO hRows hS
  exact orderedSignedEquiv_matched_indicators hp hP hFull E hO hRows hS hT hA
    (fun x y w => (hMatch x y w).mp) x

#print axioms affineLift_reconstruction_with_weighted_formula
#print axioms metricLift_reconstruction_with_weighted_formula
end
end InvariantsAndUniversality.MeasureGeometry
