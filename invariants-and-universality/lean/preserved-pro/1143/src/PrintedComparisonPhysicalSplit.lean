module
public import TypedPhysicalLinearity
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
open InvariantsAndUniversality.MeasureGeometry.MarkedMatching
universe u
variable {Y S T : Type*} [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace T]
variable {I J : Type u} {K L : Type*}
variable {Z : I→Type*} {W : J→Type*} [∀ i,MeasurableSpace (Z i)] [∀ j,MeasurableSpace (W j)]
variable {μ : Measure Y} [IsFiniteMeasure μ] {D : I→Set Y} {A : J→Set Y} {Q : I→J→Prop}
variable (C : TypedCutMatrix μ D A Q) {ν : ∀ i,Measure (Z i)} {η : ∀ j,Measure (W j)}
variable [∀ i,IsProbabilityMeasure (ν i)] [∀ j,IsProbabilityMeasure (η j)]
variable (F : TypedPhysicalFactors C ν η)

def positiveCoordinateOfFiniteMark {K' : Type*} {V : K'→Type*} [∀ k,MeasurableSpace (V k)]
    (r : ∀ k,Measure (Y×V k)) (v : ∀ k,Measure (Y×V k)) (hv : ∀ k,v k≪r k)
    [IsFiniteMeasure (markedFamilyMarginal v)] : CoordinatePositiveL1 r :=
  ⟨v,hv,by simpa only [← markedFamilyMarginal_mass] using measure_ne_top (markedFamilyMarginal v) univ⟩

theorem positiveCoordinate_finiteMark {K' : Type*} {V : K'→Type*} [∀ k,MeasurableSpace (V k)]
    {r : ∀ k,Measure (Y×V k)} (v : CoordinatePositiveL1 r) :
    IsFiniteMeasure (markedFamilyMarginal v.1) :=
  ⟨by rw [markedFamilyMarginal_mass]; exact lt_top_iff_ne_top.2 v.2.2⟩

theorem positiveCoordinate_component_finite {K' : Type*} {V : K'→Type*} [∀ k,MeasurableSpace (V k)]
    {r : ∀ k,Measure (Y×V k)} (v : CoordinatePositiveL1 r) (k : K') :
    IsFiniteMeasure (v.1 k) :=
  ⟨(ENNReal.le_tsum k).trans_lt (lt_top_iff_ne_top.2 v.2.2)⟩

def sourcePieceBank (i : I) : Measure (Y×Z i) := productBasePiece μ (ν i) (D i)
def hostPieceBank (j : J) : Measure (Y×W j) := productBasePiece μ (η j) (A j)

def typedCoordinateInsert (v : CoordinatePositiveL1 (sourcePieceBank (μ:=μ) (D:=D) (ν:=ν))) :
    CoordinatePositiveL1 (hostPieceBank (μ:=μ) (A:=A) (η:=η)) := by
  let _ : ∀ i,IsFiniteMeasure (v.1 i) := positiveCoordinate_component_finite v
  let _ : IsFiniteMeasure (markedFamilyMarginal v.1) := positiveCoordinate_finiteMark v
  let _ : IsFiniteMeasure (markedFamilyMarginal (typedFamilyInsert C F v.1)) :=
    (typedFamilyInsert_mark C F v.1 v.2.1).symm ▸ inferInstance
  exact positiveCoordinateOfFiniteMark _ _ (typedFamilyInsert_ac C F v.1)

def typedCoordinateRead (v : CoordinatePositiveL1 (hostPieceBank (μ:=μ) (A:=A) (η:=η))) :
    CoordinatePositiveL1 (sourcePieceBank (μ:=μ) (D:=D) (ν:=ν)) := by
  let _ : IsFiniteMeasure (markedFamilyMarginal v.1) := positiveCoordinate_finiteMark v
  let _ : IsFiniteMeasure (markedFamilyMarginal (typedFamilyRead C F v.1)) :=
    isFiniteMeasure_of_le _ (Measure.le_add_right le_rfl |>.trans_eq (typedFamilyRead_marginal_account C F v.1))
  exact positiveCoordinateOfFiniteMark _ _ (typedFamilyRead_ac C F v.1 v.2.1)

include F in
omit [IsFiniteMeasure μ] [∀ i,IsProbabilityMeasure (ν i)] [∀ j,IsProbabilityMeasure (η j)] in
theorem typedUnusedMarginal_finite (v : CoordinatePositiveL1 (hostPieceBank (μ:=μ) (A:=A) (η:=η))) :
    IsFiniteMeasure (typedUnusedMarginal C v.1) := by
  let _ := positiveCoordinate_finiteMark v
  exact isFiniteMeasure_of_le _ (Measure.le_add_left le_rfl |>.trans_eq (typedFamilyRead_marginal_account C F v.1))

omit [IsFiniteMeasure μ] in
theorem typedUnusedMarginal_ac (v : CoordinatePositiveL1 (hostPieceBank (μ:=μ) (A:=A) (η:=η))) :
    typedUnusedMarginal C v.1≪μ := by
  unfold typedUnusedMarginal markedFamilyMarginal
  apply Measure.absolutelyContinuous_sum_left
  intro j
  have h1 : (v.1 j).restrict (Prod.fst⁻¹' typedUnusedCells C j) ≪
      productBasePiece μ (η j) (A j) :=
    Measure.restrict_le_self.absolutelyContinuous.trans (v.2.1 j)
  refine Measure.AbsolutelyContinuous.mk fun U mU hU=>?_
  rw [Measure.map_apply measurable_fst mU]
  apply h1
  rw [← Measure.map_apply measurable_fst mU,productBasePiece,Measure.map_fst_prod,
    measure_univ,one_smul]
  exact Measure.restrict_le_self.absolutelyContinuous hU

structure ActualMarkedPositiveSplit (G : K→Measure S) (H : L→Measure T)
    (p : S→Y) (q : T→Y) where
  insert : SourcePositiveL1 G→SourcePositiveL1 H
  read : SourcePositiveL1 H→SourcePositiveL1 G
  read_insert : Function.LeftInverse read insert
  insert_add : ∀ x y,insert (x.add y)=(insert x).add (insert y)
  insert_smul : ∀ (a : ℝ≥0) x,insert (x.smul a)=(insert x).smul a
  read_add : ∀ x y,read (x.add y)=(read x).add (read y)
  read_smul : ∀ (a : ℝ≥0) x,read (x.smul a)=(read x).smul a
  insert_mark : ∀ x,(insert x).1.map q=x.1.map p
  read_mark : ∀ x,(read x).1.map p=x.1.map q
  insert_singular : ∀ x y,x.1.MutuallySingular y.1→(insert x).1.MutuallySingular (insert y).1

include F in
theorem actual_marked_positive_split_from_cuts_with_coordinates {G : K→Measure S} {H : L→Measure T}
    {p : S→Y} {q : T→Y}
    (LG : MarkedPositiveCoordinates G (sourcePieceBank (μ:=μ) (D:=D) (ν:=ν)) p (fun _=>Prod.fst))
    (LH : MarkedPositiveCoordinates H (hostPieceBank (μ:=μ) (A:=A) (η:=η)) q (fun _=>Prod.fst))
    (fixLaw : SourcePositiveL1 G) (hfix : fixLaw.1.map p=μ) :
    ∃ B : ActualMarkedPositiveSplit G H p q,∀ x,
      (LH.equiv (B.insert x)).1=typedFamilyInsert C F (LG.equiv x).1 := by
  let a (x : SourcePositiveL1 G) := LH.equiv.symm (typedCoordinateInsert C F (LG.equiv x))
  let s (x : SourcePositiveL1 H) := LG.equiv.symm (typedCoordinateRead C F (LH.equiv x))
  let r (x : SourcePositiveL1 H) : Measure Y := typedUnusedMarginal C (LH.equiv x).1
  let _ := fixLaw.2.1
  have rf (x : SourcePositiveL1 H) : IsFiniteMeasure (r x) := typedUnusedMarginal_finite C F (LH.equiv x)
  have ac (x : SourcePositiveL1 H) : r x≪fixLaw.1.map p := hfix.symm ▸ typedUnusedMarginal_ac C (LH.equiv x)
  let k (x : SourcePositiveL1 H) : SourcePositiveL1 G :=
    ⟨physicalFactorLift p fixLaw.1 (r x),
      let _ := rf x
      physicalFactorLift_finite LG.source_measurable fixLaw.1 (r x) (ac x),
      fixLaw.2.2.trans_ac (physicalFactorLift_ac _ _ _)⟩
  let b (x : SourcePositiveL1 H) := (s x).add (k x)
  have km (x : SourcePositiveL1 H) : (k x).1.map p=r x := by
    let _ := rf x
    exact physicalFactorLift_readback LG.source_measurable fixLaw.1 (r x) (ac x)
  have hs (x : SourcePositiveL1 H) : markedFamilyMarginal (typedFamilyRead C F (LH.equiv x).1)=(s x).1.map p := by
    have e : LG.equiv (s x)=typedCoordinateRead C F (LH.equiv x) := LG.equiv.apply_symm_apply _
    have h := LG.marked (s x)
    rw [e] at h
    exact h
  have ha (x : SourcePositiveL1 G) : (LH.equiv (a x)).1=typedFamilyInsert C F (LG.equiv x).1 :=
    congrArg Subtype.val (LH.equiv.apply_symm_apply _)
  have hd (x : SourcePositiveL1 H) : (LG.equiv (s x)).1=typedFamilyRead C F (LH.equiv x).1 :=
    congrArg Subtype.val (LG.equiv.apply_symm_apply _)
  refine ⟨⟨a,b,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x
    have h1 : s (a x)=x := by
      apply LG.equiv.injective
      apply Subtype.ext
      rw [hd,ha]
      let _ := positiveCoordinate_component_finite (LG.equiv x)
      exact typedFamilyRead_insert C F _ (LG.equiv x).2.1
    have h0 : r (a x)=0 := by
      change typedUnusedMarginal C (LH.equiv (a x)).1=0
      rw [ha,typedFamilyInsert_unused_zero]
    have h2 : (k (a x)).1=0 := by
      change physicalFactorLift p fixLaw.1 (r (a x))=0
      rw [h0]
      simpa only [zero_smul] using physicalFactorLift_smul LG.source_measurable
        fixLaw.1 (0:ℝ≥0) (0:Measure Y)
    apply Subtype.ext
    change (s (a x)).1+(k (a x)).1=x.1
    rw [h1,h2,add_zero]
  · intro x y
    apply LH.equiv.injective
    apply Subtype.ext
    rw [ha,LH.add,ha,ha,LG.add]
    let _ := positiveCoordinate_component_finite (LG.equiv x)
    let _ := positiveCoordinate_component_finite (LG.equiv y)
    exact typedFamilyInsert_add C F _ _
  · intro c x
    apply LH.equiv.injective
    apply Subtype.ext
    rw [ha,LH.smul,ha,LG.smul]
    let _ := positiveCoordinate_component_finite (LG.equiv x)
    exact typedFamilyInsert_smul C F c _
  · intro x y
    have a1 : s (x.add y)=(s x).add (s y) := by
      apply LG.equiv.injective
      apply Subtype.ext
      rw [hd,LG.add,hd,hd,LH.add,typedFamilyRead_add]
    have a2 : r (x.add y)=r x+r y := by
      unfold r
      rw [LH.add,typedUnusedMarginal_add]
    have k2 : (k (x.add y)).1=(k x).1+(k y).1 := by
      change physicalFactorLift p fixLaw.1 (r (x.add y))=
        physicalFactorLift p fixLaw.1 (r x)+physicalFactorLift p fixLaw.1 (r y)
      rw [a2]
      let _ := rf x
      let _ := rf y
      exact physicalFactorLift_add LG.source_measurable _ _ _
    apply Subtype.ext
    change (s (x.add y)).1+(k (x.add y)).1=((s x).1+(k x).1)+((s y).1+(k y).1)
    rw [a1,k2]
    change (s x).1+(s y).1+((k x).1+(k y).1)=_
    ac_rfl
  · intro c x
    have a1 : s (x.smul c)=(s x).smul c := by
      apply LG.equiv.injective
      apply Subtype.ext
      rw [hd,LG.smul,hd,LH.smul,typedFamilyRead_smul]
    have a2 : r (x.smul c)=c•r x := by
      unfold r
      rw [LH.smul,typedUnusedMarginal_smul]
    have k2 : (k (x.smul c)).1=c•(k x).1 := by
      change physicalFactorLift p fixLaw.1 (r (x.smul c))=c•physicalFactorLift p fixLaw.1 (r x)
      rw [a2]
      let _ := rf x
      exact physicalFactorLift_smul LG.source_measurable _ _ _
    apply Subtype.ext
    change (s (x.smul c)).1+(k (x.smul c)).1=c•((s x).1+(k x).1)
    rw [a1,k2]
    exact (smul_add c (s x).1 (k x).1).symm
  · intro x
    rw [← LH.marked]
    change markedFamilyMarginal (LH.equiv (a x)).1=x.1.map p
    rw [ha]
    let _ := positiveCoordinate_component_finite (LG.equiv x)
    exact (typedFamilyInsert_mark C F _ (LG.equiv x).2.1).trans (LG.marked x)
  · intro x
    change ((s x).1+(k x).1).map p=x.1.map q
    rw [Measure.map_add _ _ LG.source_measurable,km,← hs,← LH.marked]
    exact typedFamilyRead_marginal_account C F (LH.equiv x).1
  · intro x y h
    apply (LH.disjoint _ _).2
    simp only [ha]
    let _ := positiveCoordinate_component_finite (LG.equiv x)
    let _ := positiveCoordinate_component_finite (LG.equiv y)
    exact typedFamilyInsert_singular C F _ _ (LG.equiv x).2.1 (LG.equiv y).2.1 ((LG.disjoint x y).1 h)
  · exact ha

include F in
theorem actual_marked_positive_split_from_cuts {G : K→Measure S} {H : L→Measure T}
    {p : S→Y} {q : T→Y}
    (LG : MarkedPositiveCoordinates G (sourcePieceBank (μ:=μ) (D:=D) (ν:=ν)) p (fun _=>Prod.fst))
    (LH : MarkedPositiveCoordinates H (hostPieceBank (μ:=μ) (A:=A) (η:=η)) q (fun _=>Prod.fst))
    (fixLaw : SourcePositiveL1 G) (hfix : fixLaw.1.map p=μ) :
    Nonempty (ActualMarkedPositiveSplit G H p q) := by
  obtain ⟨B,_⟩ := actual_marked_positive_split_from_cuts_with_coordinates C F LG LH fixLaw hfix
  exact ⟨B⟩

#print axioms actual_marked_positive_split_from_cuts
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
