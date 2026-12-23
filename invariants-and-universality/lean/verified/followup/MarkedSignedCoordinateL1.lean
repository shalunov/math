module
public import Solution
public import Mathlib.MeasureTheory.VectorMeasure.Order

@[expose] public section

open Set Function MeasureTheory
open scoped ENNReal NNReal

namespace InvariantsAndUniversality.MeasureGeometry

noncomputable section

variable {S Y I J : Type*} [MeasurableSpace S] [MeasurableSpace Y]
variable {Z : J→Type*} [∀ j,MeasurableSpace (Z j)]

abbrev SourcePositiveL1 (r : I→Measure S) :=
  {m : Measure S // IsFiniteMeasure m ∧ CountablyGeneratedAC r m}

abbrev CoordinatePositiveL1 (r : ∀ j,Measure (Z j)) :=
  {m : ∀ j,Measure (Z j) // (∀ j,m j≪r j) ∧ (∑' j,m j univ)≠∞}

def SourcePositiveL1.add {r : I→Measure S} (u v : SourcePositiveL1 r) : SourcePositiveL1 r := by
  let _ := u.2.1
  let _ := v.2.1
  exact ⟨u.1+v.1,inferInstance,u.2.2.add v.2.2⟩

def SourcePositiveL1.smul {r : I→Measure S} (c : ℝ≥0) (u : SourcePositiveL1 r) : SourcePositiveL1 r := by
  let _ := u.2.1
  exact ⟨c • u.1,inferInstance,u.2.2.smul c⟩

structure MarkedPositiveCoordinates (r : I→Measure S) (h : ∀ j,Measure (Z j))
    (p : S→Y) (q : ∀ j,Z j→Y) where
  equiv : SourcePositiveL1 r≃CoordinatePositiveL1 h
  source_measurable : Measurable p
  target_measurable : ∀ j,Measurable (q j)
  add : ∀ u v,(equiv (u.add v)).1=(equiv u).1+(equiv v).1
  smul : ∀ (c : ℝ≥0) u,(equiv (u.smul c)).1=c • (equiv u).1
  marked : ∀ u,Measure.sum (fun j=>((equiv u).1 j).map (q j))=u.1.map p
  disjoint : ∀ u v,u.1.MutuallySingular v.1 ↔ ∀ j,((equiv u).1 j).MutuallySingular ((equiv v).1 j)

variable {r : I→Measure S} [∀ i,IsFiniteMeasure (r i)]
variable {h : ∀ j,Measure (Z j)} {p : S→Y} {q : ∀ j,Z j→Y}
variable (L : MarkedPositiveCoordinates r h p q)

def wrapSourceProjection (r : I→Measure S) [∀ i,IsFiniteMeasure (r i)] (u : Measure S)
    [IsFiniteMeasure u] : SourcePositiveL1 r :=
  ⟨finiteBandPart r u,inferInstance,finiteBandPart_mem r u⟩

theorem wrapSourceProjection_fixed (u : SourcePositiveL1 r) :
    let _ := u.2.1
    wrapSourceProjection r u.1=u := by
  let _ := u.2.1
  apply Subtype.ext
  exact le_antisymm (finiteBandPart_le r _) (finiteBandPart_greatest r u.2.2 le_rfl)

def MarkedPositiveCoordinates.coordinateArrow (j : J) : PositiveBandArrow r (fun _ : Unit=>h j) where
  map u := (L.equiv (wrapSourceProjection r u)).1 j
  finite u _ _ := ⟨lt_top_iff_ne_top.mpr
    (ne_top_of_le_ne_top (L.equiv (wrapSourceProjection r u)).2.2
      (ENNReal.le_tsum (f := fun k=>(L.equiv (wrapSourceProjection r u)).1 k univ) j))⟩
  mem u _ _ := (CountablyGeneratedAC.generator (fun _ : Unit=>h j) ()).trans_ac
    ((L.equiv (wrapSourceProjection r u)).2.1 j)
  add u v := by
    intro _ _
    have e : wrapSourceProjection r (u+v)=(wrapSourceProjection r u).add (wrapSourceProjection r v) :=
      Subtype.ext (finiteBandPart_add r u v)
    rw [e,L.add]
    rfl
  smul c u := by
    intro _
    have e : wrapSourceProjection r (c • u)=(wrapSourceProjection r u).smul c :=
      Subtype.ext (finiteBandPart_smul_nnreal r u c)
    rw [e,L.smul]
    rfl

theorem MarkedPositiveCoordinates.coordinateArrow_On (j : J) (μ : SourcePositiveL1 r) :
    let _ := μ.2.1
    (L.coordinateArrow j).map μ.1=(L.equiv μ).1 j := by
  let _ := μ.2.1
  change (L.equiv (wrapSourceProjection r μ.1)).1 j=_
  rw [wrapSourceProjection_fixed μ]

theorem MarkedPositiveCoordinates.coordinateArrow_singular (j : J)
    (u v : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hu : CountablyGeneratedAC r u) (hv : CountablyGeneratedAC r v)
    (hs : u.MutuallySingular v) :
    ((L.coordinateArrow j).map u).MutuallySingular ((L.coordinateArrow j).map v) := by
  change ((L.equiv (wrapSourceProjection r u)).1 j).MutuallySingular
    ((L.equiv (wrapSourceProjection r v)).1 j)
  rw [wrapSourceProjection_fixed (r := r) ⟨u,inferInstance,hu⟩,
    wrapSourceProjection_fixed (r := r) ⟨v,inferInstance,hv⟩]
  exact (L.disjoint ⟨u,inferInstance,hu⟩ ⟨v,inferInstance,hv⟩).mp hs j

def MarkedPositiveCoordinates.signedCoordinates :
    signedGeneratedBand r→ₗ[ℝ](∀ j,SignedMeasure (Z j)) :=
  LinearMap.pi (fun j=>(Submodule.subtype (signedGeneratedBand (fun _ : Unit=>h j))).comp
    (L.coordinateArrow j).toSignedLinear)

def signedCoordinateL1 (h : ∀ j,Measure (Z j)) (γ : ∀ j,SignedMeasure (Z j)) : Prop :=
  (∀ j,(γ j).totalVariation≪h j) ∧ (∑' j,(γ j).totalVariation univ)≠∞

theorem MarkedPositiveCoordinates.signedCoordinates_Jordan (s : signedGeneratedBand r) (j : J) :
    let hp := ((signed_parts_sum r s.1).mp s.2).1
    let hn := ((signed_parts_sum r s.1).mp s.2).2
    (L.signedCoordinates s j).toJordanDecomposition.posPart=
      (L.equiv ⟨s.1.toJordanDecomposition.posPart,inferInstance,hp⟩).1 j ∧
    (L.signedCoordinates s j).toJordanDecomposition.negPart=
      (L.equiv ⟨s.1.toJordanDecomposition.negPart,inferInstance,hn⟩).1 j := by
  have hJ := (L.coordinateArrow j).signedVal_Jordan (L.coordinateArrow_singular j) s
  exact ⟨hJ.1.trans (L.coordinateArrow_On j
    ⟨s.1.toJordanDecomposition.posPart,inferInstance,((signed_parts_sum r s.1).mp s.2).1⟩),
    hJ.2.trans (L.coordinateArrow_On j
    ⟨s.1.toJordanDecomposition.negPart,inferInstance,((signed_parts_sum r s.1).mp s.2).2⟩)⟩

omit [∀ i,IsFiniteMeasure (r i)] in
theorem MarkedPositiveCoordinates.positive_mass (μ : SourcePositiveL1 r) :
    (∑' j,(L.equiv μ).1 j univ)=μ.1 univ := by
  have e := congrArg (fun n : Measure Y=>n univ) (L.marked μ)
  rw [Measure.sum_apply _ MeasurableSet.univ,Measure.map_apply L.source_measurable MeasurableSet.univ,
    preimage_univ] at e
  simp_rw [Measure.map_apply (L.target_measurable _) MeasurableSet.univ,preimage_univ] at e
  exact e

theorem MarkedPositiveCoordinates.signedCoordinates_variation (s : signedGeneratedBand r) :
    (∑' j,(L.signedCoordinates s j).totalVariation univ)=s.1.totalVariation univ := by
  let a : SourcePositiveL1 r :=
    ⟨s.1.toJordanDecomposition.posPart,inferInstance,((signed_parts_sum r s.1).mp s.2).1⟩
  let b : SourcePositiveL1 r :=
    ⟨s.1.toJordanDecomposition.negPart,inferInstance,((signed_parts_sum r s.1).mp s.2).2⟩
  have e (j : J) : (L.signedCoordinates s j).totalVariation univ=
      (L.equiv a).1 j univ+(L.equiv b).1 j univ := by
    rw [SignedMeasure.totalVariation,Measure.add_apply,(L.signedCoordinates_Jordan s j).1,
      (L.signedCoordinates_Jordan s j).2]
  simp_rw [e]
  rw [ENNReal.tsum_add,L.positive_mass a,L.positive_mass b]
  rfl

theorem MarkedPositiveCoordinates.signedCoordinates_injective : Injective L.signedCoordinates := by
  intro s t hEq
  apply Subtype.ext
  have pEq : s.1.toJordanDecomposition.posPart=t.1.toJordanDecomposition.posPart := by
    let a : SourcePositiveL1 r :=
      ⟨s.1.toJordanDecomposition.posPart,inferInstance,((signed_parts_sum r s.1).mp s.2).1⟩
    let b : SourcePositiveL1 r :=
      ⟨t.1.toJordanDecomposition.posPart,inferInstance,((signed_parts_sum r t.1).mp t.2).1⟩
    have hh : L.equiv a=L.equiv b := Subtype.ext (funext fun j=>by
      rw [← (L.signedCoordinates_Jordan s j).1,← (L.signedCoordinates_Jordan t j).1,hEq])
    exact congrArg Subtype.val (L.equiv.injective hh)
  have nEq : s.1.toJordanDecomposition.negPart=t.1.toJordanDecomposition.negPart := by
    let a : SourcePositiveL1 r :=
      ⟨s.1.toJordanDecomposition.negPart,inferInstance,((signed_parts_sum r s.1).mp s.2).2⟩
    let b : SourcePositiveL1 r :=
      ⟨t.1.toJordanDecomposition.negPart,inferInstance,((signed_parts_sum r t.1).mp t.2).2⟩
    have hh : L.equiv a=L.equiv b := Subtype.ext (funext fun j=>by
      rw [← (L.signedCoordinates_Jordan s j).2,← (L.signedCoordinates_Jordan t j).2,hEq])
    exact congrArg Subtype.val (L.equiv.injective hh)
  exact (signed_eq_diff_parts s.1).trans
    ((congrArg₂ (·-·) (finite_signed_conversion_congr pEq) (finite_signed_conversion_congr nEq)).trans
      (signed_eq_diff_parts t.1).symm)

theorem MarkedPositiveCoordinates.signedCoordinates_range (γ : ∀ j,SignedMeasure (Z j)) :
    γ∈LinearMap.range L.signedCoordinates ↔ signedCoordinateL1 h γ := by
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨fun j=>?_, (L.signedCoordinates_variation s).symm ▸ measure_ne_top _ _⟩
    rw [SignedMeasure.totalVariation,(L.signedCoordinates_Jordan s j).1,(L.signedCoordinates_Jordan s j).2]
    exact ((L.equiv ⟨s.1.toJordanDecomposition.posPart,inferInstance,
      ((signed_parts_sum r s.1).mp s.2).1⟩).2.1 j).add_left
      ((L.equiv ⟨s.1.toJordanDecomposition.negPart,inferInstance,
        ((signed_parts_sum r s.1).mp s.2).2⟩).2.1 j)
  · intro hγ
    let a (j : J) := (γ j).toJordanDecomposition.posPart
    let b (j : J) := (γ j).toJordanDecomposition.negPart
    have hleA (j : J) : a j≤(γ j).totalVariation := Measure.le_add_right le_rfl
    have hleB (j : J) : b j≤(γ j).totalVariation := Measure.le_add_left le_rfl
    let A : CoordinatePositiveL1 h := ⟨a,fun j=>(hleA j).absolutelyContinuous.trans (hγ.1 j),
      ne_top_of_le_ne_top hγ.2 (ENNReal.tsum_le_tsum fun j=>hleA j univ)⟩
    let B : CoordinatePositiveL1 h := ⟨b,fun j=>(hleB j).absolutelyContinuous.trans (hγ.1 j),
      ne_top_of_le_ne_top hγ.2 (ENNReal.tsum_le_tsum fun j=>hleB j univ)⟩
    let u := L.equiv.symm A
    let v := L.equiv.symm B
    let _ := u.2.1
    let _ := v.2.1
    have eu : L.equiv u=A := L.equiv.apply_symm_apply _
    have ev : L.equiv v=B := L.equiv.apply_symm_apply _
    have hd : u.1.MutuallySingular v.1 := (L.disjoint u v).2 (by
      rw [eu,ev]
      exact fun j=>(γ j).toJordanDecomposition.mutuallySingular)
    let d : JordanDecomposition S := ⟨u.1,v.1,hd⟩
    let s : signedGeneratedBand r := ⟨d.toSignedMeasure,signed_diff_mem r u.1 v.1 u.2.2 v.2.2⟩
    have eq : s.1.toJordanDecomposition=d := JordanDecomposition.toJordanDecomposition_toSignedMeasure d
    refine ⟨s,funext fun j=>?_⟩
    have pe := (L.signedCoordinates_Jordan s j).1
    have ne := (L.signedCoordinates_Jordan s j).2
    have ep : (⟨s.1.toJordanDecomposition.posPart,inferInstance,
        ((signed_parts_sum r s.1).mp s.2).1⟩ : SourcePositiveL1 r)=u :=
      Subtype.ext (congrArg JordanDecomposition.posPart eq)
    have en : (⟨s.1.toJordanDecomposition.negPart,inferInstance,
        ((signed_parts_sum r s.1).mp s.2).2⟩ : SourcePositiveL1 r)=v :=
      Subtype.ext (congrArg JordanDecomposition.negPart eq)
    rw [ep,eu] at pe
    rw [en,ev] at ne
    exact (signed_eq_diff_parts (L.signedCoordinates s j)).trans
      ((congrArg₂ (·-·) (finite_signed_conversion_congr pe) (finite_signed_conversion_congr ne)).trans
      (signed_eq_diff_parts (γ j)).symm)

theorem signedCoordinate_nonneg_iff_negativePart_zero (w : SignedMeasure S) :
    0≤w ↔ w.toJordanDecomposition.negPart=0 := by
  constructor
  · intro h
    let h' := (VectorMeasure.le_restrict_univ_iff_le _ _).mpr h
    let a := w.toMeasureOfZeroLE univ MeasurableSet.univ h'
    let J : JordanDecomposition S := ⟨a,0,Measure.MutuallySingular.zero_right⟩
    have he : w.toJordanDecomposition=J := by
      apply SignedMeasure.toJordanDecomposition_eq
      symm
      change a.toSignedMeasure-(0 : Measure S).toSignedMeasure=w
      rw [Measure.toSignedMeasure_zero,sub_zero]
      exact SignedMeasure.toMeasureOfZeroLE_toSignedMeasure w h'
    exact congrArg JordanDecomposition.negPart he
  · intro h
    have hn : w.toJordanDecomposition.negPart.toSignedMeasure=0 :=
      (finite_signed_conversion_congr h).trans Measure.toSignedMeasure_zero
    have he : w=w.toJordanDecomposition.posPart.toSignedMeasure :=
      (signed_eq_diff_parts w).trans (by rw [hn,sub_zero])
    rw [he]
    exact Measure.zero_le_toSignedMeasure _

theorem MarkedPositiveCoordinates.signedCoordinates_nonneg (s : signedGeneratedBand r) :
    (∀ j,0≤L.signedCoordinates s j)↔0≤s.1 := by
  let b : SourcePositiveL1 r :=
    ⟨s.1.toJordanDecomposition.negPart,inferInstance,((signed_parts_sum r s.1).mp s.2).2⟩
  simp_rw [signedCoordinate_nonneg_iff_negativePart_zero]
  constructor
  · intro hh
    have hb (j : J) : (L.equiv b).1 j =0 :=
      (L.signedCoordinates_Jordan s j).2.symm.trans (hh j)
    have hz := L.positive_mass b
    simp only [hb,Measure.coe_zero,Pi.zero_apply,tsum_zero] at hz
    exact Measure.measure_univ_eq_zero.mp hz.symm
  · intro hz
    have hb : b.1 univ=0 := by change s.1.toJordanDecomposition.negPart univ=0; rw [hz]; rfl
    rw [← L.positive_mass b,ENNReal.tsum_eq_zero] at hb
    intro j
    exact (L.signedCoordinates_Jordan s j).2.trans (Measure.measure_univ_eq_zero.mp (hb j))

theorem MarkedPositiveCoordinates.signedCoordinates_order (s t : signedGeneratedBand r) :
    (∀ j,L.signedCoordinates s j≤L.signedCoordinates t j)↔s.1≤t.1 := by
  have e := L.signedCoordinates_nonneg (t-s)
  have eq : L.signedCoordinates (t-s)=L.signedCoordinates t-L.signedCoordinates s :=
    map_sub L.signedCoordinates t s
  rw [eq] at e
  simpa only [Pi.sub_apply,Submodule.coe_sub,sub_nonneg] using e

def MarkedPositiveCoordinates.signedCoordinateEquiv :
    signedGeneratedBand r ≃ₗ[ℝ] LinearMap.range L.signedCoordinates :=
  LinearEquiv.ofInjective L.signedCoordinates L.signedCoordinates_injective

theorem MarkedPositiveCoordinates.signedCoordinates_mark (s : signedGeneratedBand r) (E : Set Y)
    (mE : MeasurableSet E) :
    s.1 (p⁻¹' E)=
      ((∑' j,((L.signedCoordinates s j).toJordanDecomposition.posPart.map (q j)) E).toReal)-
      ((∑' j,((L.signedCoordinates s j).toJordanDecomposition.negPart.map (q j)) E).toReal) := by
  let a : SourcePositiveL1 r :=
    ⟨s.1.toJordanDecomposition.posPart,inferInstance,((signed_parts_sum r s.1).mp s.2).1⟩
  let b : SourcePositiveL1 r :=
    ⟨s.1.toJordanDecomposition.negPart,inferInstance,((signed_parts_sum r s.1).mp s.2).2⟩
  have ep := congrArg (fun n : Measure Y=>n E) (L.marked a)
  have en := congrArg (fun n : Measure Y=>n E) (L.marked b)
  rw [Measure.sum_apply _ mE,Measure.map_apply L.source_measurable mE] at ep en
  simp_rw [(L.signedCoordinates_Jordan s _).1,(L.signedCoordinates_Jordan s _).2]
  rw [ep,en,SignedMeasure.apply_eq_posPart_real_sub_negPart_real _ (L.source_measurable mE)]
  rfl

#print axioms MarkedPositiveCoordinates.signedCoordinateEquiv
#print axioms MarkedPositiveCoordinates.signedCoordinates_range
#print axioms MarkedPositiveCoordinates.signedCoordinates_order
#print axioms MarkedPositiveCoordinates.signedCoordinates_variation
#print axioms MarkedPositiveCoordinates.signedCoordinates_mark
end
end InvariantsAndUniversality.MeasureGeometry
