module
public import IU1183Split
public import PrintedLocalMultiplicity1141
import all IU1183Split
import all MeasureGeometry
import all Solution
@[expose] public section

namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open scoped ENNReal Cardinal Topology
set_option maxHeartbeats 800000

universe u
variable {S : Type u} {X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y → Measure S} {μ : Measure X} {p : S → X} {a : Measure S}

abbrev typeZeroRows (P : Y → Measure S) (p : S → X)
    (r : IntrinsicGeneratedTypeFamily p P (fun κ => κ = 0)) : Measure S := r.1

abbrev deterministicRows (P : Y → Measure S) (p : S → X) (j : {i // EventTrace p (P i)}) :
    Measure S := P j.1

theorem typeZero_iff_trace :
    RelativelyHomogeneous a (OriginalObservableSpace p) univ 0 ↔
      a univ ≠ 0 ∧ EventTrace p a := by
  constructor
  · intro h
    refine ⟨h.2.1,?_⟩
    intro B mB
    obtain ⟨V,hV,h⟩ := homogeneous_zero_complete h B mB
    obtain ⟨D,hD,rfl⟩ := hV
    exact ⟨D,hD,h.mono fun _ hx => propext hx.symm⟩
  · rintro ⟨hn,ht⟩
    refine ⟨MeasurableSet.univ,hn,?_⟩
    intro E _ _ _
    apply le_antisymm _ bot_le
    apply (relativeMeasuredType_min a (OriginalObservableSpace p) E).2
    refine ⟨∅,⟨fun _ h => False.elim h,?_⟩,Cardinal.mk_eq_zero _⟩
    intro B mB hB
    obtain ⟨D,mD,h⟩ := ht B mB
    refine ⟨p ⁻¹' D,?_,?_⟩
    · rw [bankField_empty]
      exact ⟨D,mD,rfl⟩
    · exact h.mono fun _ hx =>
        ⟨fun hy => ⟨hB hy,(Iff.of_eq hx).mp hy⟩,fun hy => (Iff.of_eq hx).mpr hy.2⟩

theorem trace_mem_zero [IsFiniteMeasure a] (ht : EventTrace p a) (ha : CountablyGeneratedAC P a) :
    CountablyGeneratedAC (typeZeroRows P p) a := by
  by_cases h : a univ = 0
  · rw [Measure.measure_univ_eq_zero.mp h]
    exact CountablyGeneratedAC.zero _
  · exact CountablyGeneratedAC.generator (typeZeroRows P p)
      ⟨a,inferInstance,ha,0,rfl,typeZero_iff_trace.mpr ⟨h,ht⟩⟩

variable [∀ i, IsFiniteMeasure (P i)] [IsFiniteMeasure μ]
variable (hp : Measurable p) (hP : ∀ i, (P i).map p = μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)
variable (z : {i // EventTrace p (P i)})

include hp hP hFull z in
theorem deterministic_extension (i : Y) (ha : a ≤ P i) (ht : EventTrace p a) :
    ∃ j : {i // EventTrace p (P i)}, a ≤ P j.1 := by
  let : IsFiniteMeasure a := isFiniteMeasure_of_le (P i) ha
  have hm : a.map p ≤ μ := (Measure.map_mono ha hp).trans_eq (hP i)
  let C := partialRowPatch a p μ
  have mC : MeasurableSet C := partialRowPatch_measurable a p μ
  let v := normalizedPartialRow a p μ
  let : IsFiniteMeasure v := normalizedPartialRow_finite hp hm
  have hv : v ≪ a := normalizedPartialRow_absolutelyContinuous _ _ _
  have tr : EventTrace p v := by
    intro B mB
    obtain ⟨D,mD,h⟩ := ht B mB
    exact ⟨D,mD,hv.ae_le h⟩
  have hc : v.restrict (p ⁻¹' C) = v := Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr (normalizedPartialRow_null_off hp hm))
  let w := switchLaw p v (P z.1) C
  have hw : w = v + (P z.1).restrict (p ⁻¹' Cᶜ) := by simp only [w,switchLaw,hc]
  have hmw : w.map p = μ := by
    rw [hw,Measure.map_add _ _ hp,← Measure.restrict_map hp mC.compl,hP,
      show v.map p = μ.restrict C from normalizedPartialRow_map hp hm,
      Measure.restrict_add_restrict_compl mC]
  have hgw : CountablyGeneratedAC P w := by
    rw [hw]
    exact (((CountablyGeneratedAC.generator P i).mono ha).trans_ac hv).add
      ((CountablyGeneratedAC.generator P z.1).mono Measure.restrict_le_self)
  obtain ⟨j,hj⟩ := hFull w hgw hmw
  have htr : EventTrace p (P j) := by
    rw [hj]
    exact switchLaw_trace hp tr z.2 mC
  exact ⟨⟨j,htr⟩,show a ≤ P j by
    rw [hj,hw]
    exact Measure.le_add_right (le_normalizedPartialRow hp hm)⟩

include hp hP hFull z in
theorem trace_mem_deterministicBand [IsFiniteMeasure a]
    (ht : EventTrace p a) (ha : CountablyGeneratedAC P a) :
    CountablyGeneratedAC (deterministicRows P p) a := by
  let T := deterministicRows P p
  let : ∀ j, IsFiniteMeasure (T j) := fun j => inferInstanceAs (IsFiniteMeasure (P j.1))
  let r := finiteBandRest T a
  have hle : r ≤ a := finiteBandRest_le T a
  have hsing (i : Y) : (P i).MutuallySingular r := by
    let v := P i ⊓ r
    have hv : v ≤ a := inf_le_right.trans hle
    have htv : EventTrace p v := by
      intro B mB
      obtain ⟨D,mD,h⟩ := ht B mB
      exact ⟨D,mD,hv.absolutelyContinuous.ae_le h⟩
    obtain ⟨j,hj⟩ := deterministic_extension hp hP hFull z i inf_le_left htv
    have hz : v = 0 := (Measure.MutuallySingular.self_iff v).mp
      ((finiteBandRest_singular T a j).mono inf_le_right hj)
    exact Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff_inf_le.mpr hz.le)
  have hz := (Measure.MutuallySingular.self_iff r).mp ((ha.mono hle).singular_of_each hsing)
  have h : finiteBandPart T a = a := by
    simpa only [show finiteBandRest T a = 0 from hz, add_zero] using finiteBandPart_add_rest T a
  exact (congrArg (CountablyGeneratedAC T) h).mp (finiteBandPart_mem T a)

include hp hP hFull z in
theorem deterministicBand_eq_typeZero (v : Measure S) :
    CountablyGeneratedAC (deterministicRows P p) v ↔ CountablyGeneratedAC (typeZeroRows P p) v := by
  constructor
  · intro hv
    exact hv.of_generators fun j => trace_mem_zero j.2 (CountablyGeneratedAC.generator P j.1)
  · intro hv
    apply hv.of_generators
    rintro ⟨a,hf,ha,κ,rfl,ht⟩
    exact trace_mem_deterministicBand hp hP hFull z (typeZero_iff_trace.mp ht).2 ha

#print axioms typeZero_iff_trace
#print axioms deterministicBand_eq_typeZero

include hp hP hFull z in
theorem deterministic_unique_iff_typeZero {b : X → Cardinal.{u}}
    (hb : PrintedLocalCardinalField p μ (typeZeroRows P p) b) :
    (∀ i j : {i // EventTrace p (P i)}, P i.1 = P j.1) ↔
      μ {x | 2 ≤ b x} = 0 := by
  let D := {x | 2 ≤ b x}
  have sizes (E : Set X) := actualBandRowSizes_nat_iff_fin_family (p := p) (base := μ)
    (typeZeroRows P p) E 2
  simp only [Nat.cast_ofNat] at sizes
  constructor
  · intro h
    obtain ⟨r,hr,hs⟩ := (sizes D).mp (hb.largest 2).2.1
    have hAC (i : Fin 2) : r i ≪ P z.1 :=
      CountablyGeneratedAC.constant_ac (fun j => h j z)
        ((deterministicBand_eq_typeZero hp hP hFull z _).mpr (hr i).2.1)
    have he := eq_of_eventTrace_of_ac_of_map_eq hp z.2 (hAC 0) (hAC 1)
      ((hr 0).2.2.trans (hr 1).2.2.symm)
    have hsing : (r 0).MutuallySingular (r 1) := hs (show (0 : Fin 2) ≠ 1 by decide)
    rw [← he] at hsing
    have hz := (Measure.MutuallySingular.self_iff _).mp hsing
    have hres := (hr 0).2.2
    rw [hz,Measure.map_zero] at hres
    exact Measure.restrict_eq_zero.mp hres.symm
  · intro hz i j
    obtain ⟨E,mE,hs,he⟩ := trace_split hp (hP i.1) (hP j.1) i.2 j.2
    let k (n : Fin 2) := if n = 0 then i else j
    let r (n : Fin 2) := (P (k n).1).restrict (p ⁻¹' E)
    have h2 : 2 ∈ actualBandRowSizes.{u} p μ (typeZeroRows P p) E := by
      refine (sizes E).mpr ⟨r,?_,?_⟩
      · intro n
        refine ⟨inferInstance,?_,?_⟩
        · exact (trace_mem_zero (k n).2 (CountablyGeneratedAC.generator P (k n).1)).mono
            Measure.restrict_le_self
        · rw [show r n = (P (k n).1).restrict (p ⁻¹' E) from rfl,← Measure.restrict_map hp mE,hP]
      · intro l m h
        have he : l = 0 ∧ m = 1 ∨ l = 1 ∧ m = 0 := by omega
        rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hs
        · exact hs.symm
    have hE : μ E = 0 := measure_mono_null
      (show E ⊆ (E \ D) ∪ D by intro x hx; by_cases hx' : x ∈ D <;> simp [hx,hx'])
      (measure_union_null ((hb.threshold E mE 2).mp h2) hz)
    have full (t : Y) : (P t).restrict (p ⁻¹' Eᶜ) = P t := by
      have h0 : P t (p ⁻¹' E) = 0 := by rw [← Measure.map_apply hp mE,hP,hE]
      rw [preimage_compl]
      have ht := Measure.restrict_add_restrict_compl (μ := P t) (hp mE)
      rwa [Measure.restrict_zero_set h0,zero_add] at ht
    rwa [full,full] at he

include hp hP hFull in
/-- For a nonempty affine-extreme boundary the actual type-zero multiplicity
from §11.4.1 decides the one-point alternative. -/
theorem point_iff_typeZero (h : ∃ i, AffineExtremeLift (range P) (P i)) :
    ∃ b : X → Cardinal.{u}, PrintedLocalCardinalField p μ (typeZeroRows P p) b ∧
      ((∀ i j, AffineExtremeLift (range P) (P i) → AffineExtremeLift (range P) (P j) →
          P i = P j) ↔ μ {t | 2 ≤ b t} = 0) := by
  have tr (i : Y) : AffineExtremeLift (range P) (P i) ↔ EventTrace p (P i) := by
    apply affineExtremeLift_iff_eventTrace _ hp
    · rintro _ ⟨j,rfl⟩
      exact (hP j).trans (hP i).symm
    · intro a ha hm
      have hm' : a.map p = μ := hm.trans (hP i)
      let : IsFiniteMeasure a := measure_solidHull_finite hp hm'.le
      exact hFull a ((CountablyGeneratedAC.generator P i).trans_ac ha) hm'
  obtain ⟨i,hi⟩ := h
  let : Nonempty Y := ⟨i⟩
  obtain ⟨b,_,hb,_⟩ := printed_11_4_1_local_multiplicities p hp μ P hP
  have h₀ : PrintedLocalCardinalField p μ (typeZeroRows P p) (b 0) := hb 0
  refine ⟨b 0,h₀,?_⟩
  rw [← deterministic_unique_iff_typeZero hp hP hFull ⟨i,(tr i).mp hi⟩ h₀]
  exact ⟨fun hu j k => hu j.1 k.1 ((tr _).mpr j.2) ((tr _).mpr k.2),
    fun hu j k hj hk => hu ⟨j,(tr _).mp hj⟩ ⟨k,(tr _).mp hk⟩⟩

#print axioms point_iff_typeZero
#print axioms deterministic_unique_iff_typeZero
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
