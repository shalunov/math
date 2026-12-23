module
public import RigidLiftTopology
import all RigidAffineChangeLaw
import all MeasureGeometry
import all Solution
public section

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {S Ω X Z I Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]

theorem generatedMeasure_map_AC {P : I→Measure S} {p : S→X} (hp : Measurable p)
    {μ : Measure X} (hP : ∀ j, (P j).map p=μ) {u : Measure S}
    (hu : CountablyGeneratedAC P u) :
    u.map p ≪ μ := by
  obtain ⟨J, _, hJ⟩ := hu
  apply Measure.AbsolutelyContinuous.mk
  intro A hA h0
  rw [Measure.map_apply hp hA]
  apply hJ
  rw [Measure.sum_apply _ (hp hA)]
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  rw [← Measure.map_apply hp hA,hP,h0]

variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {P : I→Measure S} {U : Y→Measure Ω}
variable [∀ i, IsFiniteMeasure (P i)] [∀ j, IsFiniteMeasure (U j)]

/-- Marginal transport for every pair of positive physical representatives.
The push is on the actual event measure algebra, not an assumed point map. -/
def SignedEquivTransportsMarginals (p : S→X) (q : Ω→Z)
    (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U) : Prop :=
  ∀ (u : Measure S) [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u)
    (hAC : u.map p ≪ μ) (v : Measure Ω) [IsFiniteMeasure v],
    (E ⟨u.toSignedMeasure,signed_toSignedMeasure_mem P u hu⟩).1=v.toSignedMeasure →
    v.map q=pushAlongEventAlgebra φ hAC

variable {p : S→X} (hp : Measurable p) {q : Ω→Z} (hq : Measurable q)
variable (hP : ∀ i, (P i).map p=μ)
variable (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
variable (hU : ∀ j, (U j).map q=pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ))
variable (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U)
variable (hE : ∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1)
variable (hMarg : SignedEquivTransportsMarginals p q φ E)

include hp hP hE hMarg in
theorem signedEquiv_image_full_row
    (hFullU : GeneratedCompleteLiftFamily U q
      (pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ))) (i : I) :
    ∃ j, E (signedPhysicalRow P i)=signedPhysicalRow U j := by
  have hPos : 0≤(E (signedPhysicalRow P i)).1 := by
    rw [← show (E 0).1=0 by simp]
    exact (hE _ _).mpr (by
      change 0 ≤ (P i).toSignedMeasure
      simpa using (Measure.toSignedMeasure_le_toSignedMeasure_iff (0 : Measure S) (P i)).mpr (Measure.zero_le _))
  obtain ⟨v, hfin, hv, e⟩ := exists_positive_measure_of_positive_signed hPos
  letI := hfin
  have hAC := generatedMeasure_map_AC hp hP (CountablyGeneratedAC.generator P i)
  have hV := hMarg (P i) (CountablyGeneratedAC.generator P i) hAC v (congrArg Subtype.val e)
  have hm : v.map q=pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ) := by
    rw [hV]
    ext B hB
    rw [pushAlongEventAlgebra_apply _ _ hB,pushAlongEventAlgebra_apply _ _ hB,hP]
  obtain ⟨j, hj⟩ := hFullU v hv hm
  refine ⟨j, e.trans (Subtype.ext ?_)⟩
  change v.toSignedMeasure=(U j).toSignedMeasure
  ext A hA
  simp only [Measure.toSignedMeasure_apply_measurable hA,measureReal_def,hj]

include hp hP hU hE hMarg in
theorem signedEquiv_preimage_full_row
    (hFullP : GeneratedCompleteLiftFamily P p μ) (j : Y) :
    ∃ i, E (signedPhysicalRow P i)=signedPhysicalRow U j := by
  have hPos : 0≤(E.symm (signedPhysicalRow U j)).1 := by
    change (0 : signedGeneratedBand P).1 ≤ (E.symm (signedPhysicalRow U j)).1
    rw [← hE]
    simp only [map_zero,LinearEquiv.apply_symm_apply]
    change 0 ≤ (U j).toSignedMeasure
    simpa using (Measure.toSignedMeasure_le_toSignedMeasure_iff (0 : Measure Ω) (U j)).mpr (Measure.zero_le _)
  obtain ⟨u,hfin,hu,e⟩ := exists_positive_measure_of_positive_signed hPos
  letI := hfin
  have he := (E.symm_apply_eq.mp e).symm
  have hAC := generatedMeasure_map_AC hp hP hu
  have hm := (hMarg u hu hAC (U j) (congrArg Subtype.val he)).symm.trans (hU j)
  have hmu := le_antisymm ((pushAlongEventAlgebra_le_iff φ hAC Measure.AbsolutelyContinuous.rfl).mp hm.le)
    ((pushAlongEventAlgebra_le_iff φ Measure.AbsolutelyContinuous.rfl hAC).mp hm.ge)
  obtain ⟨i,hi⟩ := hFullP u hu hmu
  refine ⟨i,(congrArg E (Subtype.ext ?_)).trans he⟩
  change (P i).toSignedMeasure = u.toSignedMeasure
  ext A hA
  simp only [Measure.toSignedMeasure_apply_measurable hA,measureReal_def,hi]

variable (P U) in
@[expose] def fullSignedLiftInclusion (x : signedLiftSet P) : signedGeneratedBand P :=
  ⟨x.1, by
    obtain ⟨i, e⟩ := x.2
    rw [← e]
    exact (signedPhysicalRow P i).2⟩

theorem fullSignedLiftInclusion_injective : Injective (fullSignedLiftInclusion P) :=
  fun _ _ h => Subtype.ext (congrArg (fun u : signedGeneratedBand P => u.1) h)

theorem signedEquiv_restricts_to_affine_lifts
    (hConv : Convex ℝ (signedLiftSet P))
    (hFwd : ∀ i, ∃ j, E (signedPhysicalRow P i)=signedPhysicalRow U j)
    (hRev : ∀ j, ∃ i, E (signedPhysicalRow P i)=signedPhysicalRow U j) :
    ∃ t : signedLiftSet P ≃ signedLiftSet U, IsAffineEquivOn hConv t ∧
      ∀ x, (t x).1=(E (fullSignedLiftInclusion P x)).1 := by
  let f (x : signedLiftSet P) : signedLiftSet U :=
    ⟨(E (fullSignedLiftInclusion P x)).1, by
      obtain ⟨i,hi⟩ := x.2
      obtain ⟨j,hj⟩ := hFwd i
      refine ⟨j,?_⟩
      exact (congrArg Subtype.val ((congrArg E (Subtype.ext hi.symm)).trans hj)).symm⟩
  have hfinj : Injective f := fun x y h =>
    fullSignedLiftInclusion_injective (E.injective (Subtype.ext (congrArg (fun u : signedLiftSet U => u.1) h)))
  have hfsurj : Surjective f := by
    intro y
    obtain ⟨j,hj⟩ := y.2
    obtain ⟨i,hi⟩ := hRev j
    exact ⟨signedLiftMember P i,Subtype.ext ((congrArg Subtype.val hi).trans hj)⟩
  let t := Equiv.ofBijective f ⟨hfinj,hfsurj⟩
  refine ⟨t,?_,fun _ => rfl⟩
  intro x y a b ha hb hab
  change (E (fullSignedLiftInclusion P ⟨a • x.1+b • y.1,_⟩)).1 =
    a • (E (fullSignedLiftInclusion P x)).1+b • (E (fullSignedLiftInclusion P y)).1
  rw [show fullSignedLiftInclusion P ⟨a • x.1+b • y.1,hConv x.2 y.2 ha hb hab⟩ =
    a • fullSignedLiftInclusion P x + b • fullSignedLiftInclusion P y from rfl,
    map_add,map_smul,map_smul]
  rfl

#print axioms signedEquiv_image_full_row
#print axioms signedEquiv_preimage_full_row
#print axioms signedEquiv_restricts_to_affine_lifts
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {Ω Z Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]

theorem affineEquivOn_trans {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] [AddCommGroup Z] [Module ℝ Z] {A : Set V} {B : Set W} {C : Set Z}
    {hA : Convex ℝ A} {hB : Convex ℝ B} {t : A ≃ B} {s : B ≃ C}
    (ht : IsAffineEquivOn hA t) (hs : IsAffineEquivOn hB s) :
    IsAffineEquivOn hA (t.trans s) := by
  intro x y a b ha hb hab
  change (s (t ⟨a • x.1+b • y.1,_⟩)).1 = _
  rw [show t ⟨a • x.1+b • y.1,hA x.2 y.2 ha hb hab⟩ =
    ⟨a • (t x).1+b • (t y).1,hB (t x).2 (t y).2 ha hb hab⟩ from Subtype.ext (ht x y a b ha hb hab)]
  exact hs (t x) (t y) a b ha hb hab

variable (T : Y→Measure Ω) [∀ j, IsFiniteMeasure (T j)]
variable {q : Ω→Z} (hq : Measurable q) {ν : Measure Z} [IsFiniteMeasure ν]
variable (hT : ∀ j, (T j).map q=ν) {J : Z→ℝ≥0∞} (hJ : Measurable J)
variable (hJb : ∀ᵐ z ∂ν, 0<J z ∧ J z<⊤)
variable [∀ j, IsFiniteMeasure (baseReweightedFamily T q J j)]

include hq hT hJ hJb in
theorem affine_baseReweightEquiv
    (hFull : GeneratedCompleteLiftFamily T q ν) :
    ∃ t : signedLiftSet T ≃ signedLiftSet (baseReweightedFamily T q J),
      IsAffineEquivOn (signedLiftSet_convex hq hT hFull) t ∧
      ∀ j, t (signedLiftMember T j)=signedLiftMember (baseReweightedFamily T q J) j := by
  let U := baseReweightedFamily T q J
  let pick (x : signedLiftSet T) : Y := Classical.choose x.2
  have hPick (x : signedLiftSet T) : (T (pick x)).toSignedMeasure=x.1 := Classical.choose_spec x.2
  have hInv (i : Y) : (U i).withDensity ((fun z => (J z)⁻¹)∘q)=T i := by
    have e : ∀ᵐ z ∂(T i).map q, 0<J z ∧ J z<⊤ := by rwa [hT]
    have e' := ae_of_ae_map hq.aemeasurable e
    exact withDensity_inv_same (hJ.comp hq) (e'.mono fun _ e => ne_of_gt e.1)
      (e'.mono fun _ e => ne_of_lt e.2)
  let f (x : signedLiftSet T) : signedLiftSet U := signedLiftMember U (pick x)
  have hf (i : Y) : f (signedLiftMember T i)=signedLiftMember U i := by
    have e : T (pick (signedLiftMember T i))=T i := measure_of_toSigned_eq _ _ (hPick _)
    apply Subtype.ext
    exact Measure.toSignedMeasure_congr (congrArg (fun m : Measure Ω => m.withDensity (J∘q)) e)
  have hfInj : Injective f := by
    intro x y e
    have e₁ : (U (pick x)).toSignedMeasure=(U (pick y)).toSignedMeasure := congrArg (fun z : signedLiftSet U => z.1) e
    have e₂ := congrArg (fun m : Measure Ω => m.withDensity ((fun z => (J z)⁻¹)∘q))
      (measure_of_toSigned_eq _ _ e₁)
    rw [hInv,hInv] at e₂
    exact Subtype.ext ((hPick x).symm.trans ((Measure.toSignedMeasure_congr e₂).trans (hPick y)))
  have hfSurj : Surjective f := by
    intro y
    obtain ⟨i,hi⟩ := y.2
    exact ⟨signedLiftMember T i,(hf i).trans (Subtype.ext hi)⟩
  let t := Equiv.ofBijective f ⟨hfInj,hfSurj⟩
  refine ⟨t,?_,hf⟩
  intro x y a b ha hb hab
  let z := (⟨a • x.1+b • y.1,signedLiftSet_convex hq hT hFull x.2 y.2 ha hb hab⟩ : signedLiftSet T)
  have e : T (pick z)=a.toNNReal • T (pick x)+b.toNNReal • T (pick y) := by
    apply measure_of_toSigned_eq
    rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_smul,Measure.toSignedMeasure_smul,
      NNReal.smul_def,NNReal.smul_def,Real.coe_toNNReal a ha,Real.coe_toNNReal b hb,hPick,hPick,hPick]
  have eU : U (pick z)=a.toNNReal • U (pick x)+b.toNNReal • U (pick y) := by
    change (T (pick z)).withDensity (J∘q)=_
    rw [e,withDensity_add_measure]
    have hsmul (c : ℝ≥0) (i : Y) :
        (c • T i).withDensity (J∘q)=c • U i := by
      simpa only [ENNReal.smul_def,U,baseReweightedFamily] using
        (withDensity_smul_measure (μ := T i) (c : ℝ≥0∞) (J∘q))
    rw [hsmul,hsmul]
  change (U (pick z)).toSignedMeasure =
    a • (U (pick x)).toSignedMeasure+b • (U (pick y)).toSignedMeasure
  rw [Measure.toSignedMeasure_congr eU,Measure.toSignedMeasure_add,Measure.toSignedMeasure_smul,
    Measure.toSignedMeasure_smul,NNReal.smul_def,NNReal.smul_def,Real.coe_toNNReal a ha,Real.coe_toNNReal b hb]

theorem overlapDistance_eq_half_totalVariation (u v : Measure Ω)
    [IsFiniteMeasure u] [IsFiniteMeasure v] (hm : u univ=v univ) :
    overlapDistance u v = ((u.toSignedMeasure-v.toSignedMeasure).totalVariation univ).toReal / 2 := by
  let a := u-u⊓v
  let b := v-u⊓v
  have ha : a+(u⊓v)=u := Measure.sub_add_cancel_of_le inf_le_left
  have hb : b+(u⊓v)=v := Measure.sub_add_cancel_of_le inf_le_right
  have hab : a ⟂ₘ b := finite_measure_meet_residuals_singular u v
  have e : u.toSignedMeasure-v.toSignedMeasure=a.toSignedMeasure-b.toSignedMeasure := by
    rw [← Measure.toSignedMeasure_congr ha,← Measure.toSignedMeasure_congr hb,
      Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
    abel
  have ea : a univ=u univ-(u⊓v) univ := Measure.sub_apply MeasurableSet.univ inf_le_left
  have eb : b univ=v univ-(u⊓v) univ := Measure.sub_apply MeasurableSet.univ inf_le_right
  let K : JordanDecomposition Ω := ⟨a,b,hab⟩
  have hK : (a.toSignedMeasure-b.toSignedMeasure).toJordanDecomposition=K :=
    SignedMeasure.toJordanDecomposition_eq (j := K) (by rfl)
  rw [overlapDistance,e,SignedMeasure.totalVariation,hK]
  change _ = ((a+b) univ).toReal/2
  rw [Measure.add_apply,ea,eb,hm,ENNReal.toReal_add (ENNReal.sub_ne_top (measure_ne_top _ _))
      (ENNReal.sub_ne_top (measure_ne_top _ _)),ENNReal.toReal_sub_of_le ((inf_le_right : u⊓v≤v) univ) (measure_ne_top _ _)]
  ring

#print axioms affine_baseReweightEquiv
#print axioms overlapDistance_eq_half_totalVariation
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {S Ω X Z I Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {P : I→Measure S} {T : Y→Measure Ω}
variable [∀ i, IsFiniteMeasure (P i)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S→X} (hp : Measurable p) {q : Ω→Z} (hq : Measurable q)
variable (hP : ∀ i, (P i).map p=μ) (hT : ∀ j, (T j).map q=ν)

theorem pushBaseAlongEventAlgebra_eq_of_mass
    (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
    (hMass : ∀ a, (φ a).1 univ=a.1 univ) :
    pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)=ν := by
  ext B hB
  let a := φ.symm (EventMeasureAlgebra.ofSet ν hB)
  rw [pushAlongEventAlgebra_apply _ _ hB]
  have e := hMass a
  change (φ (φ.symm (EventMeasureAlgebra.ofSet ν hB))).1 univ = a.1 univ at e
  rw [φ.apply_symm_apply,a.rep_restrict,Measure.restrict_apply MeasurableSet.univ,univ_inter] at e
  change (ν.restrict B) univ = μ a.rep at e
  rwa [Measure.restrict_apply MeasurableSet.univ,univ_inter,eq_comm] at e

include hq hT in
theorem reweightedFamily_finite_for_baseIso (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν) (j : Y) :
    IsFiniteMeasure (baseReweightedFamily T q
      ((pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)).rnDeriv ν) j) := by
  have hJ := pushBaseAlongEventAlgebra_J φ
  have hM := baseReweightedFamily_marginal hq hT
    (Measure.measurable_rnDeriv (pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)) ν) j
  rw [hJ.1] at hM
  exact measure_solidHull_finite hq hM.le

include hp hq hP hT in
/-- The exact converse: transport of the actual base marginals by a
surjective signed lattice isometry induces the affine full-row bijection.
It preserves half-total variation when the base algebra isomorphism
preserves measure. No topological regularity of either original space. -/
theorem signedLatticeIsometry_induces_affine_lift_bijection
    (hFullP : GeneratedCompleteLiftFamily P p μ) (hFullT : GeneratedCompleteLiftFamily T q ν)
    (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν) :
    let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
    let J := m.rnDeriv ν
    let U := baseReweightedFamily T q J
    letI : ∀ j, IsFiniteMeasure (U j) := reweightedFamily_finite_for_baseIso hq hT φ
    ∀ (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U),
      (∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1) →
      (∀ z : signedGeneratedBand P, (E z).1.totalVariation univ=z.1.totalVariation univ) →
      SignedEquivTransportsMarginals p q φ E →
      ∃ t : signedLiftSet P ≃ signedLiftSet T,
        IsAffineEquivOn (signedLiftSet_convex hp hP hFullP) t ∧
        (∀ i j, t (signedLiftMember P i)=signedLiftMember T j ↔
          E (signedPhysicalRow P i)=signedPhysicalRow U j) ∧
        ((∀ a, (φ a).1 univ=a.1 univ) →
          ∀ i i' j j', t (signedLiftMember P i)=signedLiftMember T j →
            t (signedLiftMember P i')=signedLiftMember T j' →
            overlapDistance (T j) (T j')=overlapDistance (P i) (P i')) := by
  dsimp only
  let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
  let J := m.rnDeriv ν
  let U := baseReweightedFamily T q J
  letI : ∀ j, IsFiniteMeasure (U j) := reweightedFamily_finite_for_baseIso hq hT φ
  intro E hE hTV hMarg
  change signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U at E
  have hJm : Measurable J := Measure.measurable_rnDeriv _ _
  have hJ := pushBaseAlongEventAlgebra_J φ
  have hNU : ∀ j, (U j).map q=m := fun j =>
    (baseReweightedFamily_marginal hq hT hJm j).trans hJ.1
  have hFullU : GeneratedCompleteLiftFamily U q m := by
    have e : ν.withDensity J = m := hJ.1
    rw [← e]
    exact baseReweightedFamily_generated_complete hq hT hJm hJ.2 hFullT
  obtain ⟨s,has,hs⟩ := signedEquiv_restricts_to_affine_lifts E (signedLiftSet_convex hp hP hFullP)
    (signedEquiv_image_full_row hp hP φ E hE hMarg hFullU)
    (signedEquiv_preimage_full_row hp hP φ hNU E hE hMarg hFullP)
  obtain ⟨r,har,hr⟩ := affine_baseReweightEquiv T hq hT hJm hJ.2 hFullT
  let t := s.trans r.symm
  have hRow (i : I) (j : Y) : t (signedLiftMember P i)=signedLiftMember T j ↔
      E (signedPhysicalRow P i)=signedPhysicalRow U j := by
    change r.symm (s (signedLiftMember P i))=signedLiftMember T j ↔ _
    rw [r.symm_apply_eq,hr]
    constructor
    · intro e
      apply Subtype.ext
      exact (hs (signedLiftMember P i)).symm.trans (congrArg (fun x : signedLiftSet U => x.1) e)
    · intro e
      apply Subtype.ext
      exact (hs (signedLiftMember P i)).trans (congrArg (fun x : signedGeneratedBand U => x.1) e)
  refine ⟨t,affineEquivOn_trans has (isAffineEquivOn_symm har (hL := signedLiftSet_convex hq hNU hFullU)),hRow,?_⟩
  intro hm i i' j j' e e'
  have hm' : m=ν := pushBaseAlongEventAlgebra_eq_of_mass φ hm
  have hSame (j : Y) : U j=T j := by
    change (T j).withDensity (J∘q)=T j
    have hOne : J =ᵐ[(T j).map q] (fun _ => 1) := by
      rw [hT,show J = ν.rnDeriv ν from congrArg (fun μ' : Measure Z => μ'.rnDeriv ν) hm']
      exact Measure.rnDeriv_self ν
    exact (withDensity_congr_ae (ae_of_ae_map hq.aemeasurable hOne)).trans withDensity_one
  rw [← hSame j,← hSame j']
  have hPmass (i : I) : P i univ=μ univ := by
    simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ] using
      (congrArg (fun m : Measure X => m univ) (hP i))
  have hUmass (j : Y) : U j univ=m univ := by
    simpa only [Measure.map_apply hq MeasurableSet.univ,preimage_univ] using
      (congrArg (fun m : Measure Z => m univ) (hNU j))
  rw [overlapDistance_eq_half_totalVariation _ _ ((hUmass j).trans (hUmass j').symm),
    overlapDistance_eq_half_totalVariation _ _ ((hPmass i).trans (hPmass i').symm)]
  have hs₀ := hTV (signedPhysicalRow P i - signedPhysicalRow P i')
  have hmSub : E (signedPhysicalRow P i-signedPhysicalRow P i') =
      E (signedPhysicalRow P i)-E (signedPhysicalRow P i') := by
    have es (a b : signedGeneratedBand P) : a-b=a+(-1 : ℝ) • b := by
      apply Subtype.ext
      change a.1-b.1=a.1+(-1 : ℝ) • b.1
      ext A hA
      simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
      ring
    rw [es,map_add,map_smul]
    apply Subtype.ext
    change (E (signedPhysicalRow P i)).1+(-1 : ℝ) • (E (signedPhysicalRow P i')).1 =
      (E (signedPhysicalRow P i)).1-(E (signedPhysicalRow P i')).1
    ext A hA
    simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
    ring
  rw [hmSub,(hRow i j).mp e,(hRow i' j').mp e'] at hs₀
  rw [show (U j).toSignedMeasure-(U j').toSignedMeasure =
      (signedPhysicalRow U j-signedPhysicalRow U j').1 from rfl,hs₀]
  rfl

#print axioms signedLatticeIsometry_induces_affine_lift_bijection
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {P : Y→Measure S} {U : Y→Measure Ω}
variable [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (U j)]
variable {p : S→X} (hp : Measurable p) {q : Ω→Z} (hq : Measurable q)
variable (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
variable (hU : ∀ j, (U j).map q=pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ))
variable (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U)

theorem pushAlongEventAlgebra_congr_measure {a b : Measure X} (ha : a≪μ) (hb : b≪μ) (h : a=b) :
    pushAlongEventAlgebra φ ha=pushAlongEventAlgebra φ hb := by
  subst b
  rfl

include hp hq hU in
theorem weightedFormula_recovers_indicator_rows (hW : LiftWeightFormula P U p q φ E)
    {A : Set X} {B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (e : φ (EventMeasureAlgebra.ofSet μ hA)=EventMeasureAlgebra.ofSet ν hB) (x : Y) :
    (E (signedPositiveMember P ((P x).restrict (p ⁻¹' A))
        ((CountablyGeneratedAC.generator P x).mono Measure.restrict_le_self))).1 =
      ((U x).restrict (q ⁻¹' B)).toSignedMeasure := by
  let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
  let a : X→ℝ := A.indicator 1
  let fp (z : X) := ENNReal.ofReal (a z)
  let fn (z : X) := ENNReal.ofReal (-a z)
  let α := μ.withDensity fp
  let β := μ.withDensity fn
  let α' := pushAlongEventAlgebra φ (withDensity_absolutelyContinuous μ fp)
  let β' := pushAlongEventAlgebra φ (withDensity_absolutelyContinuous μ fn)
  let gp := α'.rnDeriv m
  let gn := β'.rnDeriv m
  have hfp : fp=A.indicator 1 := by
    funext z; by_cases h : z∈A <;> simp [fp,a,h]
  have hfn : fn=0 := by
    funext z; by_cases h : z∈A <;> simp [fn,a,h]
  have hα : α=μ.restrict A := by
    change μ.withDensity fp=_
    rw [hfp,withDensity_indicator hA,withDensity_one]
  have hβ : β=0 := by
    change μ.withDensity fn=_
    rw [hfn,withDensity_zero]
  have hα' : α'=m.restrict B :=
    (pushAlongEventAlgebra_congr_measure φ (withDensity_absolutelyContinuous μ fp)
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) hα).trans
      (pushAlongEventAlgebra_restrict φ Measure.AbsolutelyContinuous.rfl hA hB e)
  have hβ' : β'=0 := by
    rw [show β'=pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.zero μ) from
      pushAlongEventAlgebra_congr_measure φ (withDensity_absolutelyContinuous μ fn) _ hβ]
    ext D hD
    rw [pushAlongEventAlgebra_apply _ _ hD]
    rfl
  have hgp : gp =ᵐ[m] B.indicator 1 := by
    change α'.rnDeriv m =ᵐ[m] _
    rw [hα']
    exact (Measure.rnDeriv_restrict m m hB).trans
      ((Measure.rnDeriv_self m).mono (fun z hz => by
        by_cases h : z∈B <;> simp [h,hz]))
  have hgn : gn =ᵐ[m] 0 := by
    change β'.rnDeriv m =ᵐ[m] _
    rw [hβ']
    exact Measure.rnDeriv_zero _
  have hAup : (P x).withDensity (fp∘p)=(P x).restrict (p ⁻¹' A) := by
    rw [hfp,show (A.indicator (1 : X→ℝ≥0∞) ∘ p) = (p ⁻¹' A).indicator 1 from by
      funext z; by_cases h : p z∈A <;> simp [h]]
    rw [withDensity_indicator (hp hA),withDensity_one]
  have hAun : (P x).withDensity (fn∘p)=0 := by
    rw [hfn]; exact withDensity_zero
  have hBup : (U x).withDensity (gp∘q)=(U x).restrict (q ⁻¹' B) := by
    have h : gp =ᵐ[(U x).map q] B.indicator 1 := by rwa [hU]
    rw [show (U x).withDensity (gp∘q) = (U x).withDensity (B.indicator 1∘q) from
      withDensity_congr_ae (ae_of_ae_map hq.aemeasurable h)]
    rw [show (B.indicator (1 : Z→ℝ≥0∞) ∘ q) = (q ⁻¹' B).indicator 1 from by
      funext z; by_cases h : q z∈B <;> simp [h]]
    rw [withDensity_indicator (hq hB),withDensity_one]
  have hBun : (U x).withDensity (gn∘q)=0 := by
    have h : gn =ᵐ[(U x).map q] 0 := by rwa [hU]
    exact (withDensity_congr_ae (ae_of_ae_map hq.aemeasurable h)).trans withDensity_zero
  obtain ⟨hap,han,hbp,hbn,h⟩ := hW x a (measurable_const.indicator hA)
    ((integrable_const (1 : ℝ)).indicator hA)
  letI : IsFiniteMeasure ((P x).withDensity (fp∘p)) := hap
  letI : IsFiniteMeasure ((P x).withDensity (fn∘p)) := han
  letI : IsFiniteMeasure ((U x).withDensity (gp∘q)) := hbp
  letI : IsFiniteMeasure ((U x).withDensity (gn∘q)) := hbn
  change (E (signedPositiveMember P ((P x).withDensity (fp∘p)) _ -
    signedPositiveMember P ((P x).withDensity (fn∘p)) _)).1 =
    ((U x).withDensity (gp∘q)).toSignedMeasure-((U x).withDensity (gn∘q)).toSignedMeasure at h
  have ep : signedPositiveMember P ((P x).withDensity (fp∘p))
      ((CountablyGeneratedAC.generator P x).trans_ac (withDensity_absolutelyContinuous _ _)) =
      signedPositiveMember P ((P x).restrict (p ⁻¹' A))
        ((CountablyGeneratedAC.generator P x).mono Measure.restrict_le_self) :=
    Subtype.ext (Measure.toSignedMeasure_congr hAup)
  have en : signedPositiveMember P ((P x).withDensity (fn∘p))
      ((CountablyGeneratedAC.generator P x).trans_ac (withDensity_absolutelyContinuous _ _)) = 0 :=
    Subtype.ext ((Measure.toSignedMeasure_congr hAun).trans Measure.toSignedMeasure_zero)
  have sub0 (u : signedGeneratedBand P) : u-0=u := Subtype.ext (sub_zero u.1)
  rw [ep,en,sub0,Measure.toSignedMeasure_congr hBup,Measure.toSignedMeasure_congr hBun,
    Measure.toSignedMeasure_zero,sub_zero] at h
  exact h

#print axioms weightedFormula_recovers_indicator_rows
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S→X} (hp : Measurable p) {q : Ω→Z} (hq : Measurable q)
variable (hP : ∀ j, (P j).map p=μ) (hT : ∀ j, (T j).map q=ν)

theorem eventMeasureAlgebra_ofSet_univ_exact (θ : Measure X) [IsFiniteMeasure θ] :
    EventMeasureAlgebra.ofSet θ MeasurableSet.univ = (⊤ : EventMeasureAlgebra θ) := by
  apply top_unique
  change (⊤ : EventMeasureAlgebra θ).1 ≤ θ.restrict univ
  rw [Measure.restrict_univ]
  obtain ⟨D,_,e⟩ := (⊤ : EventMeasureAlgebra θ).2
  rw [e]
  exact Measure.restrict_le_self

theorem signedPhysicalRow_cut_sum {Ω : Type*} [MeasurableSpace Ω]
    (V : Y→Measure Ω) [∀ j, IsFiniteMeasure (V j)] {D : Set Ω} (hD : MeasurableSet D) (y : Y) :
    signedPositiveMember V ((V y).restrict D)
      ((CountablyGeneratedAC.generator V y).mono Measure.restrict_le_self) +
    signedPositiveMember V ((V y).restrict Dᶜ)
      ((CountablyGeneratedAC.generator V y).mono Measure.restrict_le_self) = signedPhysicalRow V y := by
  apply Subtype.ext
  change ((V y).restrict D).toSignedMeasure+((V y).restrict Dᶜ).toSignedMeasure = (V y).toSignedMeasure
  rw [← Measure.toSignedMeasure_add,Measure.toSignedMeasure_congr (Measure.restrict_add_restrict_compl hD)]

include hp hq hP hT in
/-- Formula (11.⋯) itself determines the base: indicators force
conjugation of every physical base switch. -/
theorem weightedFormula_forces_actual_baseSwitch
    (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν) :
    let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
    let J := m.rnDeriv ν
    let U := baseReweightedFamily T q J
    letI : ∀ j, IsFiniteMeasure (U j) := reweightedFamily_finite_for_baseIso hq hT φ
    ∀ E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U,
      LiftWeightFormula P U p q φ E →
      ∀ a, EventCutMatch P T p q a (φ a) := by
  dsimp only
  let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
  let J := m.rnDeriv ν
  let U := baseReweightedFamily T q J
  letI : ∀ j, IsFiniteMeasure (U j) := reweightedFamily_finite_for_baseIso hq hT φ
  intro E hW a
  change signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U at E
  have hJ := pushBaseAlongEventAlgebra_J φ
  have hJm : Measurable J := Measure.measurable_rnDeriv _ _
  have hNU : ∀ j, (U j).map q=m := fun j =>
    (baseReweightedFamily_marginal hq hT hJm j).trans hJ.1
  let b := φ a
  let A := a.rep
  let B := b.rep
  have hA : MeasurableSet A := a.rep_measurable
  have hB : MeasurableSet B := b.rep_measurable
  have hEq : φ (EventMeasureAlgebra.ofSet μ hA)=EventMeasureAlgebra.ofSet ν hB := by
    rw [show EventMeasureAlgebra.ofSet μ hA=a from Subtype.ext a.rep_restrict.symm]
    exact Subtype.ext b.rep_restrict
  have hRow (x : Y) : (E (signedPhysicalRow P x)).1=(U x).toSignedMeasure := by
    have e := weightedFormula_recovers_indicator_rows hp hq φ hNU E hW MeasurableSet.univ MeasurableSet.univ
      (by rw [eventMeasureAlgebra_ofSet_univ_exact,eventMeasureAlgebra_ofSet_univ_exact,φ.map_top]) x
    have eP : (P x).restrict (p ⁻¹' univ)=P x := by simp
    have eU : (U x).restrict (q ⁻¹' univ)=U x := by simp
    have eV : signedPositiveMember P ((P x).restrict (p ⁻¹' univ))
        ((CountablyGeneratedAC.generator P x).mono Measure.restrict_le_self) = signedPhysicalRow P x :=
      Subtype.ext (Measure.toSignedMeasure_congr eP)
    rwa [eV,Measure.toSignedMeasure_congr eU] at e
  let v (x : Y) := signedPositiveMember P ((P x).restrict (p ⁻¹' A))
    ((CountablyGeneratedAC.generator P x).mono Measure.restrict_le_self)
  let w (x : Y) := signedPositiveMember P ((P x).restrict (p ⁻¹' A)ᶜ)
    ((CountablyGeneratedAC.generator P x).mono Measure.restrict_le_self)
  have hLeft (x : Y) : (E (v x)).1=((U x).restrict (q ⁻¹' B)).toSignedMeasure :=
    weightedFormula_recovers_indicator_rows hp hq φ hNU E hW hA hB hEq x
  have hRight (x : Y) : (E (w x)).1=((U x).restrict (q ⁻¹' B)ᶜ).toSignedMeasure := by
    have hc := congrArg (fun z : signedGeneratedBand P => (E z).1)
      (signedPhysicalRow_cut_sum P (hp hA) x)
    change (E (v x+w x)).1 = _ at hc
    rw [map_add] at hc
    change (E (v x)).1+(E (w x)).1 = _ at hc
    rw [hLeft,hRow] at hc
    have hSplit : ((U x).restrict (q ⁻¹' B)).toSignedMeasure+
        ((U x).restrict (q ⁻¹' B)ᶜ).toSignedMeasure = (U x).toSignedMeasure :=
      (Measure.toSignedMeasure_add _ _).symm.trans
        (Measure.toSignedMeasure_congr (Measure.restrict_add_restrict_compl (hq hB)))
    exact add_left_cancel (hc.trans hSplit.symm)
  have hOut (x y : Y) :
      (E (v x+w y)).1=(physicalPaste U q B x y).toSignedMeasure := by
    rw [map_add]
    change (E (v x)).1+(E (w y)).1=_
    rw [hLeft,hRight]
    exact (Measure.toSignedMeasure_add _ _).symm
  have hIn (x y : Y) : (v x+w y).1=(physicalPaste P p A x y).toSignedMeasure := by
    exact (Measure.toSignedMeasure_add _ _).symm
  have hMatch (x y z : Y) : P z=physicalPaste P p A x y ↔
      U z=physicalPaste U q B x y := by
    constructor
    · intro h
      have e₀ : signedPhysicalRow P z = v x+w y := Subtype.ext
        ((Measure.toSignedMeasure_congr h).trans (hIn x y).symm)
      apply measure_of_toSigned_eq
      rw [← hRow,e₀,hOut]
    · intro h
      have e₀ : E (signedPhysicalRow P z)=E (v x+w y) := Subtype.ext
        ((hRow z).trans ((Measure.toSignedMeasure_congr h).trans (hOut x y).symm))
      apply measure_of_toSigned_eq
      exact (congrArg (fun a : signedGeneratedBand P => a.1) (E.injective e₀)).trans (hIn x y)
  change PhysicalCutMatch P T p q A B
  intro x y z
  rw [hMatch]
  have hD : (physicalPaste T q B x y).withDensity (J∘q)=physicalPaste U q B x y := by
    change _=((T x).withDensity (J∘q)).restrict (q ⁻¹' B) +
      ((T y).withDensity (J∘q)).restrict (q ⁻¹' B)ᶜ
    rw [physicalPaste,withDensity_add_measure,restrict_withDensity (hq hB),restrict_withDensity (hq hB).compl]
  have hInv (l : Measure Ω) (hl : l.map q=ν) :
      (l.withDensity (J∘q)).withDensity ((fun z => (J z)⁻¹)∘q)=l := by
    have e : ∀ᵐ z ∂l.map q, 0<J z ∧ J z<⊤ := by rw [hl]; exact hJ.2
    have e' := ae_of_ae_map hq.aemeasurable e
    exact withDensity_inv_same (hJm.comp hq) (e'.mono fun _ e => ne_of_gt e.1)
      (e'.mono fun _ e => ne_of_lt e.2)
  constructor
  · intro h
    rw [← hD] at h
    exact (hInv (T z) (hT z)).symm.trans ((congrArg (fun l : Measure Ω =>
      l.withDensity ((fun z => (J z)⁻¹)∘q)) h).trans
      (hInv _ (by
        rw [physicalPaste,Measure.map_add _ _ hq,← Measure.restrict_map hq hB,
          ← preimage_compl,← Measure.restrict_map hq hB.compl,hT,hT,
          Measure.restrict_add_restrict_compl hB])))
  · intro h
    exact (congrArg (fun l : Measure Ω => l.withDensity (J∘q)) h).trans hD

#print axioms weightedFormula_forces_actual_baseSwitch
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {P : Y→Measure S} {U : Y→Measure Ω}
variable [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (U j)]
variable {p : S→X} (hp : Measurable p) {q : Ω→Z} (hq : Measurable q)
variable (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
variable (hU : ∀ j, (U j).map q=pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ))
variable (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U)

theorem signedEquiv_map_sub_exact (a b : signedGeneratedBand P) : E (a-b)=E a-E b := by
  have es : a-b=a+(-1 : ℝ) • b := by
    apply Subtype.ext
    change a.1-b.1=a.1+(-1 : ℝ) • b.1
    ext C hC
    simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
    ring
  rw [es,map_add,map_smul]
  apply Subtype.ext
  change (E a).1+(-1 : ℝ) • (E b).1=(E a).1-(E b).1
  ext C hC
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
  ring

theorem toSignedMeasure_totalVariation_exact {Ω : Type*} [MeasurableSpace Ω]
    (u : Measure Ω) [IsFiniteMeasure u] : u.toSignedMeasure.totalVariation=u := by
  rw [← sub_zero u.toSignedMeasure,← Measure.toSignedMeasure_zero,SignedMeasure.totalVariation,
    Measure.toJordanDecomposition_toSignedMeasure_sub,Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart,Measure.sub_zero,Measure.zero_sub,add_zero]

theorem signedEquiv_mass_of_lattice_isometry
    (hPos : SignedBandMapPositive E.toLinearMap)
    (hTV : ∀ z : signedGeneratedBand P, (E z).1.totalVariation univ=z.1.totalVariation univ) :
    ∀ z : signedGeneratedBand P, (E z).1 univ=z.1 univ := by
  have ePos (z : signedGeneratedBand P) (hz : 0≤z.1) : (E z).1 univ=z.1 univ := by
    obtain ⟨u,huf,hu,he⟩ := exists_positive_measure_of_positive_signed hz
    obtain ⟨v,hvf,hv,he'⟩ := exists_positive_measure_of_positive_signed (hPos z hz)
    letI := huf
    letI := hvf
    change E z = ⟨v.toSignedMeasure,signed_toSignedMeasure_mem U v hv⟩ at he'
    have h := hTV z
    rw [he',show z.1=u.toSignedMeasure from congrArg (fun z : signedGeneratedBand P => z.1) he] at h
    change v.toSignedMeasure.totalVariation univ = u.toSignedMeasure.totalVariation univ at h
    rw [toSignedMeasure_totalVariation_exact,toSignedMeasure_totalVariation_exact] at h
    rw [he',he]
    change v.toSignedMeasure univ=u.toSignedMeasure univ
    rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,measureReal_def,measureReal_def,h]
  intro z
  have e₀ := (signed_parts_sum P z.1).mp ((signedGeneratedBand_mem_iff P z.1).mp z.2)
  let u := signedPositiveMember P z.1.toJordanDecomposition.posPart e₀.1
  let v := signedPositiveMember P z.1.toJordanDecomposition.negPart e₀.2
  have e : z=u-v := Subtype.ext (signed_eq_diff_parts z.1)
  rw [e,signedEquiv_map_sub_exact]
  change ((E u).1-(E v).1) univ=(u.1-v.1) univ
  rw [sub_apply,sub_apply,ePos u (Measure.zero_le_toSignedMeasure _),ePos v (Measure.zero_le_toSignedMeasure _)]

include hp hq hU in
theorem weightedFormula_lattice_isometry_implies_signedMassLeftInverse
    (hW : LiftWeightFormula P U p q φ E)
    (hO : ∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1)
    (hTV : ∀ z : signedGeneratedBand P, (E z).1.totalVariation univ=z.1.totalVariation univ) :
    SignedMassLeftInverse U P E.toLinearMap := by
  have hPos : SignedBandMapPositive E.toLinearMap := by
    intro z hz
    change 0 ≤ (E z).1
    rw [← show (E 0).1=0 by simp]
    exact (hO 0 z).mpr hz
  refine ⟨hPos,signedEquiv_mass_of_lattice_isometry E hPos hTV,?_⟩
  intro x
  have e := weightedFormula_recovers_indicator_rows hp hq φ hU E hW MeasurableSet.univ MeasurableSet.univ
    (by rw [eventMeasureAlgebra_ofSet_univ_exact,eventMeasureAlgebra_ofSet_univ_exact,φ.map_top]) x
  have eP : (P x).restrict (p ⁻¹' univ)=P x := by simp
  have eU : (U x).restrict (q ⁻¹' univ)=U x := by simp
  have eV : signedPositiveMember P ((P x).restrict (p ⁻¹' univ))
      ((CountablyGeneratedAC.generator P x).mono Measure.restrict_le_self) = signedPhysicalRow P x :=
    Subtype.ext (Measure.toSignedMeasure_congr eP)
  rwa [eV,Measure.toSignedMeasure_congr eU] at e

#print axioms weightedFormula_lattice_isometry_implies_signedMassLeftInverse
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {P : Y→Measure S} {U : Y→Measure Ω}
variable [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (U j)]
variable {p : S→X} (hp : Measurable p) {q : Ω→Z} (hq : Measurable q)
variable (φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν)
variable (hU : ∀ j, (U j).map q=pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ))
variable (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U)

theorem CountablyGeneratedAC.restrict_each {u : Measure S} (hu : CountablyGeneratedAC P u)
    {A : Set S} (hA : MeasurableSet A) :
    CountablyGeneratedAC (fun j => (P j).restrict A) (u.restrict A) := by
  obtain ⟨J,hJ,hAC⟩ := hu
  refine ⟨J,hJ,?_⟩
  have e := hAC.restrict A
  rwa [Measure.restrict_sum _ hA] at e

theorem PositiveBandArrow.map_congr_finite (D : PositiveBandArrow P U) {a b : Measure S}
    [IsFiniteMeasure a] [IsFiniteMeasure b] (h : a=b) : D.map a=D.map b := by
  subst b
  rfl

theorem arrow_restrict_mass_from_row_cuts (D : PositiveBandArrow P U)
    (hRow : ∀ j, D.map (P j)=U j)
    (hMass : ∀ (u : Measure S) [IsFiniteMeasure u], CountablyGeneratedAC P u → (D.map u) univ=u univ)
    {A : Set S} (hA : MeasurableSet A) {B : Set Ω} (hB : MeasurableSet B)
    (hLeft : ∀ j, D.map ((P j).restrict A)=(U j).restrict B)
    (hRight : ∀ j, D.map ((P j).restrict Aᶜ)=(U j).restrict Bᶜ)
    (u : Measure S) [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u) :
    (D.map u) B=u A := by
  have re (C : Set S) (hC : MeasurableSet C) (D₀ : Set Ω) (hD₀ : MeasurableSet D₀)
      (h : ∀ j, D.map ((P j).restrict C)=(U j).restrict D₀) :
      (D.map (u.restrict C)) D₀ᶜ=0 := by
    have he := massPreservingArrow_transfers_control D hRow hMass (fun j => (P j).restrict C)
      (fun j => (CountablyGeneratedAC.generator P j).mono Measure.restrict_le_self)
      (u.restrict C) (hu.restrict_each hC)
    obtain ⟨J,hJ,hAC⟩ := he
    apply hAC
    rw [Measure.sum_apply _ hD₀.compl]
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    change (D.map ((P (j : Y)).restrict C)) D₀ᶜ=0
    rw [h,Measure.restrict_apply hD₀.compl,compl_inter_self,measure_empty]
  have eL := re A hA B hB hLeft
  have eR := re Aᶜ hA.compl Bᶜ hB.compl hRight
  have eS : (D.map (u.restrict A)) B=(D.map (u.restrict A)) univ := by
    rw [← measure_add_measure_compl hB,eL,add_zero]
  rw [compl_compl] at eR
  have eAdd := (D.map_congr_finite (Measure.restrict_add_restrict_compl (μ := u) hA)).symm.trans
    (D.add (u.restrict A) (u.restrict Aᶜ))
  rw [eAdd,Measure.add_apply,eR,add_zero,eS,hMass _ (hu.mono Measure.restrict_le_self),
    Measure.restrict_apply MeasurableSet.univ,univ_inter]

include hp hq hU in
theorem weightedFormula_lattice_isometry_transports_all_marginals
    (hW : LiftWeightFormula P U p q φ E)
    (hO : ∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1)
    (hTV : ∀ z : signedGeneratedBand P, (E z).1.totalVariation univ=z.1.totalVariation univ) :
    SignedEquivTransportsMarginals p q φ E := by
  have hF := weightedFormula_lattice_isometry_implies_signedMassLeftInverse hp hq φ hU E hW hO hTV
  let D := signedBandArrow E.toLinearMap hF.positive
  have hD (a : Measure S) [IsFiniteMeasure a] (ha : CountablyGeneratedAC P a) :
      letI := D.finite a ha
      (D.map a).toSignedMeasure=(E (signedPositiveMember P a ha)).1 := by
    letI := D.finite a ha
    have e := (D.signedVal_positive a ha).symm
    change (D.map a).toSignedMeasure=(D.toSignedLinear (signedPositiveMember P a ha)).1 at e
    rw [show D.toSignedLinear=E.toLinearMap from signedBandArrow_toSignedLinear E.toLinearMap hF.positive] at e
    exact e
  intro u huf hu hAC v hvf he
  letI := huf
  letI := hvf
  have hSame : D.map u=v := by
    haveI : IsFiniteMeasure (D.map u) := D.finite u hu
    apply measure_of_toSigned_eq
    exact (hD u hu).trans he
  ext B hB
  let a := φ.symm (EventMeasureAlgebra.ofSet ν hB)
  let A := a.rep
  have hA : MeasurableSet A := a.rep_measurable
  have hEq : φ (EventMeasureAlgebra.ofSet μ hA)=EventMeasureAlgebra.ofSet ν hB := by
    rw [show EventMeasureAlgebra.ofSet μ hA=a from Subtype.ext a.rep_restrict.symm]
    exact φ.apply_symm_apply _
  have hLeft (j : Y) : D.map ((P j).restrict (p ⁻¹' A))=(U j).restrict (q ⁻¹' B) := by
    haveI : IsFiniteMeasure (D.map ((P j).restrict (p ⁻¹' A))) :=
      D.finite _ ((CountablyGeneratedAC.generator P j).mono Measure.restrict_le_self)
    apply measure_of_toSigned_eq
    exact (hD _ ((CountablyGeneratedAC.generator P j).mono Measure.restrict_le_self)).trans
      (weightedFormula_recovers_indicator_rows hp hq φ hU E hW hA hB hEq j)
  have hRight (j : Y) : D.map ((P j).restrict (p ⁻¹' A)ᶜ)=(U j).restrict (q ⁻¹' B)ᶜ := by
    let c := D.map ((P j).restrict (p ⁻¹' A)ᶜ)
    let d := (U j).restrict (q ⁻¹' B)ᶜ
    let e := (U j).restrict (q ⁻¹' B)
    letI : IsFiniteMeasure c := D.finite _ ((CountablyGeneratedAC.generator P j).mono Measure.restrict_le_self)
    have e₁ := (D.add ((P j).restrict (p ⁻¹' A)) ((P j).restrict (p ⁻¹' A)ᶜ)).symm.trans
      (D.map_congr_finite (Measure.restrict_add_restrict_compl (μ := P j) (hp hA)))
    rw [hLeft] at e₁
    have he₁ : e+c=U j := e₁.trans (signedMassLeftInverse_arrow_row E.toLinearMap hF j)
    have he₂ : e+d=U j := Measure.restrict_add_restrict_compl (hq hB)
    have he₃ : e.toSignedMeasure+c.toSignedMeasure=e.toSignedMeasure+d.toSignedMeasure := by
      rw [← Measure.toSignedMeasure_add,← Measure.toSignedMeasure_add,
        Measure.toSignedMeasure_congr (he₁.trans he₂.symm)]
    exact measure_of_toSigned_eq _ _ (add_left_cancel he₃)
  rw [Measure.map_apply hq hB,pushAlongEventAlgebra_apply_image φ hAC hA hB hEq,Measure.map_apply hp hA,
    ← hSame]
  exact arrow_restrict_mass_from_row_cuts D (signedMassLeftInverse_arrow_row E.toLinearMap hF)
    (signedMassLeftInverse_arrow_mass E.toLinearMap hF) (hp hA) (hq hB) hLeft hRight u hu

#print axioms weightedFormula_lattice_isometry_transports_all_marginals
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal SignedVariation
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S→X} (hp : Measurable p) {q : Ω→Z} (hq : Measurable q)
variable (hP : ∀ j, (P j).map p=μ) (hT : ∀ j, (T j).map q=ν)
variable (hFullP : GeneratedCompleteLiftFamily P p μ) (hFullT : GeneratedCompleteLiftFamily T q ν)
variable {R : ℕ→Set X} (hR : ∀ n, ObservationRankLevel P p μ {A | MeasurableSet A} n (R n)) (hR₂ : μ (R 2)ᶜ=0)
variable {R' : ℕ→Set Z} (hR' : ∀ n, ObservationRankLevel T q ν {A | MeasurableSet A} n (R' n)) (hR'₂ : ν (R' 2)ᶜ=0)

include hp hq hP hT hFullP hFullT hR hR₂ hR' hR'₂ in
/-- The affine branch of Reconstruction: uniqueness refers to the
printed L1 formula itself, not an extra switch-match assumption. -/
theorem affineLift_exact_unique_reconstruction [Nonempty Y]
    (t : signedLiftSet P ≃ signedLiftSet T) (ht : IsAffineEquivOn (signedLiftSet_convex hp hP hFullP) t)
    (hrow : ∀ j : Y, t (signedLiftMember P j)=signedLiftMember T j) :
    (∃! φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν,
      let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
      let J := m.rnDeriv ν
      let U := baseReweightedFamily T q J
      letI : ∀ j, IsFiniteMeasure (U j) := reweightedFamily_finite_for_baseIso hq hT φ
      ∃! E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand U,
        (∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1) ∧
        (∀ z : signedGeneratedBand P, (E z).1.totalVariation univ=z.1.totalVariation univ) ∧
        LiftWeightFormula P U p q φ E ∧ SignedEquivTransportsMarginals p q φ E) ∧
    (liftVariationTopology P = liftVariationTopology T ∧
      liftBanachWeakTopology P = liftBanachWeakTopology T) := by
  obtain ⟨φ,hφ,hφu,hJ,hJb,hB,hUmap,hU,E,hE,hi,hTV,hO,hUniq,hW⟩ :=
    affineLift_reconstruction_with_weighted_formula hp hq hP hT hFullP hFullT hR hR₂ hR' hR'₂ t ht hrow
  refine ⟨?_,affineLift_homeomorphism_two_topologies hp hq hP hT hFullP hFullT hR hR₂ hR' hR'₂ t ht hrow⟩
  refine ⟨φ,?_,?_⟩
  · dsimp only
    refine ⟨E,⟨hO,hTV,hW,weightedFormula_lattice_isometry_transports_all_marginals hp hq φ hUmap E hW hO hTV⟩,?_⟩
    intro F hF
    exact LinearEquiv.toLinearMap_injective (hUniq F.toLinearMap
      (weightedFormula_lattice_isometry_implies_signedMassLeftInverse hp hq φ hUmap F hF.2.2.1 hF.1 hF.2.1))
  · intro ψ hψ
    obtain ⟨F,hF,_⟩ := hψ
    exact hφu ψ (weightedFormula_forces_actual_baseSwitch hp hq hP hT ψ F hF.2.2.1)

include hp hq hP hT hFullP hFullT hR hR₂ hR' hR'₂ in
/-- Printed metric Reconstruction, including the literal a.e. identity
of the base Radon–Nikodym factor, and both actual family topologies. -/
theorem metricLift_exact_unique_reconstruction [Nonempty Y]
    (hMass : ∀ y, T y univ=P y univ)
    (hIso : ∀ y z, overlapDistance (T y) (T z)=overlapDistance (P y) (P z)) :
    (∃! φ : EventMeasureAlgebra μ ≃o EventMeasureAlgebra ν,
      let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
      (∀ a, (φ a).1 univ=a.1 univ) ∧ m=ν ∧ m.rnDeriv ν =ᵐ[ν] 1 ∧
      ∃! E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand T,
        (∀ z w : signedGeneratedBand P, (E z).1≤(E w).1 ↔ z.1≤w.1) ∧
        (∀ z : signedGeneratedBand P, (E z).1.totalVariation univ=z.1.totalVariation univ) ∧
        LiftWeightFormula P T p q φ E ∧ SignedEquivTransportsMarginals p q φ E) ∧
    (liftVariationTopology P = liftVariationTopology T ∧
      liftBanachWeakTopology P = liftBanachWeakTopology T) := by
  obtain ⟨φ,hφ,hφm,hφu,hm,E,hE,hi,hTV,hO,hUniq,hW⟩ :=
    metricLift_reconstruction_with_weighted_formula hp hq hP hT hFullP hFullT hR hR₂ hR' hR'₂ hMass hIso
  refine ⟨?_,metricLift_homeomorphism_two_topologies hp hq hP hT hFullP hFullT hR hR₂ hR' hR'₂ hMass hIso⟩
  have hTm : ∀ j, (T j).map q=pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ) :=
    fun j => (hT j).trans hm.symm
  refine ⟨φ,⟨hφm,hm,?_,?_⟩,?_⟩
  · rw [hm]
    exact Measure.rnDeriv_self _
  · refine ⟨E,⟨hO,hTV,hW,weightedFormula_lattice_isometry_transports_all_marginals hp hq φ hTm E hW hO hTV⟩,?_⟩
    intro F hF
    exact LinearEquiv.toLinearMap_injective (hUniq F.toLinearMap
      (weightedFormula_lattice_isometry_implies_signedMassLeftInverse hp hq φ hTm F hF.2.2.1 hF.1 hF.2.1))
  · intro ψ hψ
    obtain ⟨hψm,hψmass,hψJ,F,hF,_⟩ := hψ
    let m := pushAlongEventAlgebra ψ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
    let J := m.rnDeriv ν
    let U := baseReweightedFamily T q J
    have hSame (j : Y) : U j=T j := by
      change (T j).withDensity (J∘q)=T j
      have hOne : J =ᵐ[(T j).map q] (fun _ => 1) := by rw [hT]; exact hψJ
      exact (withDensity_congr_ae (ae_of_ae_map hq.aemeasurable hOne)).trans withDensity_one
    have e : U=T := funext hSame
    have aux (V : Y→Measure Ω) [∀ j, IsFiniteMeasure (V j)]
        (hV : V=U) (E' : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand V)
        (hE' : LiftWeightFormula P V p q ψ E') : ∀ a, EventCutMatch P T p q a (ψ a) := by
      subst V
      exact weightedFormula_forces_actual_baseSwitch hp hq hP hT ψ E' hE'
    exact hφu ψ (aux T e.symm F hF.2.2.1) hψm

#print axioms affineLift_exact_unique_reconstruction
#print axioms metricLift_exact_unique_reconstruction
end
end InvariantsAndUniversality.MeasureGeometry
