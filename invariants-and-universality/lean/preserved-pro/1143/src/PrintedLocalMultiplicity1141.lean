module
public import OriginalFibreMaharamRecovered
public import ActualMarkedCoordinateThresholds
public import BlockCanonicalMarkedReindex
public import RecoverableLabels

@[expose] public section

open Set Function MeasureTheory Filter
open scoped ENNReal NNReal Cardinal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section

open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
open InvariantsAndUniversality.MeasureGeometry.MarkedMatching
open InvariantsAndUniversality.MeasureGeometry.RelativeDivisibility
open InvariantsAndUniversality.MeasureExtensions

universe u
variable {S : Type u} {Y I : Type*} [MeasurableSpace S] [MeasurableSpace Y]
variable {p : S→Y} {hp : Measurable p} {base : Measure Y}

def IntrinsicGeneratedTypeFamily (p : S→Y) (G : I→Measure S) (Q : Cardinal.{u}→Prop) :
    Set (Measure S) :=
  {r | IsFiniteMeasure r ∧ CountablyGeneratedAC G r ∧
    ∃ κ,Q κ ∧ RelativelyHomogeneous r (OriginalObservableSpace p) univ κ}

theorem intrinsicTypeBand_eq_selected_original_bank (G : I→Measure S)
    (P : OriginalFibreBank p hp base)
    (hP : ∀ μ : Measure S,IsFiniteMeasure μ→(CountablyGeneratedAC G μ↔CountablyGeneratedAC P.row μ))
    (Q : Cardinal.{u}→Prop) (μ : Measure S) :
    let J := {j : P.slots // Q (P.type j)}
    let H := IntrinsicGeneratedTypeFamily p G Q
    CountablyGeneratedAC (fun j : J=>P.row j.1) μ ↔ CountablyGeneratedAC (fun j : H=>j.1) μ := by
  let J := {j : P.slots // Q (P.type j)}
  let H := IntrinsicGeneratedTypeFamily p G Q
  let r (j : J) := P.row j.1
  let _ : ∀ j,IsFiniteMeasure (P.row j) := P.finite
  let _ : ∀ j,IsFiniteMeasure (r j) := fun j=>P.finite j.1
  have left (j : J) : CountablyGeneratedAC (fun h : H=>h.1) (r j) := by
    let h : H := ⟨r j,P.finite j.1,
      (hP _ (P.finite j.1)).mpr (CountablyGeneratedAC.generator P.row j.1),
      P.type j.1,j.2,P.homogeneous j.1⟩
    exact CountablyGeneratedAC.generator (fun h : H=>h.1) h
  have right (a : H) : CountablyGeneratedAC r a.1 := by
    let _ := a.2.1
    obtain ⟨κ,hκ,hH⟩ := a.2.2.2
    have g := (hP a.1 a.2.1).mp a.2.2.1
    apply (countablyGeneratedAC_iff_double_singular r a.1).mpr
    intro ν hν
    apply Measure.mutuallySingular_iff_disjoint.mpr
    rw [disjoint_iff]
    let w := a.1⊓ν
    have hw : CountablyGeneratedAC P.row w := g.mono inf_le_left
    have sep (j : P.slots) : (P.row j).MutuallySingular w := by
      by_cases h : Q (P.type j)
      · exact (hν ⟨j,h⟩).mono le_rfl inf_le_right
      · have d := distinct_homogeneous_types_singular a.1 (P.row j)
          (OriginalObservableSpace p) hH (P.homogeneous j) (fun e=>h (e ▸ hκ))
        exact d.symm.mono le_rfl inf_le_left
    exact (Measure.MutuallySingular.self_iff w).mp (hw.singular_of_each sep)
  exact ⟨fun h=>h.of_generators left,fun h=>h.of_generators right⟩

abbrev FibreOfCardinal (κ : Cardinal.{u}) :=
  (RelativeFibreShape.ofCardinal κ).Fibre

theorem FibreOfCardinal_nonempty (κ : Cardinal.{u}) : Nonempty (FibreOfCardinal κ) := by
  change Nonempty ((RelativeFibreShape.ofCardinal κ).Fibre)
  generalize RelativeFibreShape.ofCardinal κ=s
  cases s
  · exact ⟨⟨()⟩⟩
  · exact ⟨⟨fun _ _=>false⟩⟩
  · exact ⟨fun _ _=>false⟩

theorem FibreOfCardinal_zero_subsingleton : Subsingleton (FibreOfCardinal (0 : Cardinal.{u})) := by
  change Subsingleton ((RelativeFibreShape.ofCardinal (0 : Cardinal.{u})).Fibre)
  rw [show RelativeFibreShape.ofCardinal (0 : Cardinal.{u})=.point by simp [RelativeFibreShape.ofCardinal]]
  infer_instance

def fibreTypeSlot (P : OriginalFibreBank p hp base) (κ : Cardinal.{u}) :=
  {j : P.slots // P.type j=κ}

structure OriginalFibreDeck (P : OriginalFibreBank p hp base) where
  laws : ∀ κ,Measure (FibreOfCardinal κ)
  prob : ∀ κ,IsProbabilityMeasure (laws κ)
  fair_on_type : ∀ κ,Nonempty (fibreTypeSlot P κ)→(RelativeFibreShape.ofCardinal κ).Fair (laws κ)
  read : ∀ κ,fibreTypeSlot P κ→S→FibreOfCardinal κ
  readable : ∀ κ j,Measurable (read κ j)
  output : ∀ κ j,(P.row j.1).map (fun x=>(p x,read κ j x))=
    (base.restrict (P.domain j.1)).prod (laws κ)
  complete : ∀ κ j,EventTrace (fun x=>(p x,read κ j x)) (P.row j.1)

set_option maxHeartbeats 1500000 in
theorem original_bank_has_fibre_deck (P : OriginalFibreBank p hp base) : Nonempty (OriginalFibreDeck P) := by
  classical
  let _ : ∀ i,IsFiniteMeasure (P.row i) := P.finite
  have homogeneous (κ : Cardinal.{u}) (j : fibreTypeSlot P κ) :
      RelativelyHomogeneous (P.row j.1) (OriginalObservableSpace p) univ κ := by
    let i := j.1
    exact (congrArg (fun c=>RelativelyHomogeneous (P.row i) (OriginalObservableSpace p) univ c) j.2) ▸
      P.homogeneous i
  let C (κ : Cardinal.{u}) (j : fibreTypeSlot P κ) :=
    Classical.choice (canonical_homogeneous_fibre_chart_recovered (P.row j.1)
      (OriginalObservableSpace p) (actualBase_le p hp) κ (homogeneous κ j))
  let ν (κ : Cardinal.{u}) : Measure (FibreOfCardinal κ) :=
    if h : Nonempty (fibreTypeSlot P κ) then (C κ (Classical.choice h)).law
    else Measure.dirac (Classical.choice (FibreOfCardinal_nonempty κ))
  have prob (κ : Cardinal.{u}) : IsProbabilityMeasure (ν κ) := by
    by_cases h : Nonempty (fibreTypeSlot P κ)
    · simpa only [ν,dite_eq_left h] using (C κ (Classical.choice h)).probability
    · simp only [ν,dite_eq_right h]; infer_instance
  have fair (κ : Cardinal.{u}) (h : Nonempty (fibreTypeSlot P κ)) :
      (RelativeFibreShape.ofCardinal κ).Fair (ν κ) := by
    simpa only [ν,dite_eq_left h] using (C κ (Classical.choice h)).fair
  have uniq (κ : Cardinal.{u}) (j : fibreTypeSlot P κ) : (C κ j).law=ν κ := by
    let _ : IsProbabilityMeasure (ν κ) := prob κ
    let _ : IsProbabilityMeasure (C κ j).law := (C κ j).probability
    exact RelativeFibreShape.fair_unique_recovered _ _ _ (C κ j).fair (fair κ ⟨j⟩)
  have proofC (κ : Cardinal.{u}) (j : fibreTypeSlot P κ) :=
    physical_chart_on_literal_original_base p hp (P.row j.1) _ (C κ j)
  refine ⟨⟨ν,prob,fair,fun κ j=>(C κ j).read,fun κ j=>(C κ j).measurable,?_,?_⟩⟩
  · intro κ j
    exact (proofC κ j).1.trans (by rw [P.marked j.1,uniq κ j])
  · intro κ j A mA
    obtain ⟨E,mE,e⟩ := (proofC κ j).2 A mA
    exact ⟨E,mE,e.mono fun x h=>propext h.symm⟩

theorem deck_selected_coordinate_isom (P : OriginalFibreBank p hp base) (D : OriginalFibreDeck P)
    (Q : Cardinal.{u}→Prop) :
    Nonempty (MarkedPositiveCoordinates (fun j : {j : P.slots // Q (P.type j)}=>P.row j.1)
      (fun j : {j : P.slots // Q (P.type j)} =>
        (base.restrict (P.domain j.1)).prod (D.laws (P.type j.1))) p (fun _=>Prod.fst)) := by
  let K := {j : P.slots // Q (P.type j)}
  let r (j : K) := P.row j.1
  let ν (j : K) := (base.restrict (P.domain j.1)).prod (D.laws (P.type j.1))
  let read (j : K) (x : S) := (p x,D.read (P.type j.1) ⟨j.1,rfl⟩ x)
  let C : ActualPrincipalChartBank r ν p (fun _=>Prod.fst) :=
    ⟨fun i j h=>P.disjoint (fun e=>h (Subtype.ext e)),read,
      fun j=>hp.prodMk (D.readable _ _),fun j=>D.complete _ _,fun j=>D.output _ _,
      hp,fun _=>measurable_fst,fun _=>rfl⟩
  let _ : ∀ j,IsFiniteMeasure (r j) := fun j=>P.finite j.1
  obtain ⟨L,_⟩ := actual_principal_marked_coordinates r ν p (fun _=>Prod.fst) C
  exact ⟨L⟩

theorem original_intrinsic_field_of_partition (G : I→Measure S) [IsFiniteMeasure base]
    (P : OriginalFibreBank p hp base) (D : OriginalFibreDeck P)
    (hP : ∀ w : Measure S,IsFiniteMeasure w→(CountablyGeneratedAC G w↔CountablyGeneratedAC P.row w))
    (Q : Cardinal.{u}→Prop) (F : ℕ→Set Y) (mF : ∀ n,MeasurableSet (F n))
    (dj : Pairwise (Disjoint on F)) (co : base (⋃ n,F n)ᶜ=0)
    (st : ∀ n,StableCount base (fun j : {j : P.slots // Q (P.type j)}=>P.domain j.1) (F n)) :
    let H := IntrinsicGeneratedTypeFamily p G Q
    let b := slotField base (fun j : {j : P.slots // Q (P.type j)}=>P.domain j.1) F
    @Measurable Y Cardinal.{u} _ ⊤ b ∧ (range b).Countable ∧
      ActualBandCardinalField p base (fun j : H=>j.1) b ∧
      (∀ c : Y→Cardinal.{u},@Measurable Y Cardinal.{u} _ ⊤ c→(range c).Countable→
        ActualBandCardinalField p base (fun j : H=>j.1) c→b=ᵐ[base]c) ∧
      ((∀ κ,Q κ→0<κ) → ∀ x,0<b x→ℵ₀≤b x) := by
  classical
  let K := {j : P.slots // Q (P.type j)}
  let H := IntrinsicGeneratedTypeFamily p G Q
  let r (j : K) := P.row j.1
  let A (j : K) := P.domain j.1
  let ν (j : K) := D.laws (P.type j.1)
  let Z (j : K) := FibreOfCardinal (P.type j.1)
  let b := slotField base A F
  let _ : ∀ j,MeasurableSpace (Z j) := fun j=>inferInstanceAs (MeasurableSpace (FibreOfCardinal (P.type j.1)))
  let _ : ∀ j,IsProbabilityMeasure (ν j) := fun j=>D.prob _
  have mA (j : K) : MeasurableSet (A j) := P.measurable_domain j.1
  obtain ⟨L⟩ := deck_selected_coordinate_isom P D Q
  have liftCopies (j : K) (h : 0<P.type j.1) : ∃ e : ℕ↪K,∀ n,A (e n)=A j := by
    obtain ⟨e,he⟩ := P.repeated j.1 h
    exact ⟨⟨fun n=>⟨e n,(he n).2.symm ▸ j.2⟩,fun _ _ h=>e.injective (Subtype.ext_iff.mp h)⟩,fun n=>(he n).1⟩
  have rep : DiffuseCopiesRepeated A Z := fun j h=>liftCopies j (by
    by_contra hn
    have e : P.type j.1=0 := nonpos_iff_eq_zero.mp (le_of_not_gt hn)
    exact h (show Subsingleton (FibreOfCardinal (P.type j.1)) from e.symm ▸ FibreOfCardinal_zero_subsingleton))
  have all (E : Set Y) (mE : MeasurableSet E) (k : Cardinal.{u}) :
      k∈actualBandRowSizes p base (fun j : H=>j.1) E↔admittedTrackSize base A E k := by
    rw [← actualBandRowSizes_eq_of_band p base r (fun j : H=>j.1)
      (fun w _=>intrinsicTypeBand_eq_selected_original_bank G P hP Q w) E,
      markedCoordinate_row_sizes p base r A ν L E]
    exact product_row_size_iff_actual_tracks base A mA Z ν rep mE k
  have mb := slotField_measurable base A F mF dj
  have cb := slotField_range_countable base A F
  have ht : CharacterizesTrackSizes base A b := fun _ mE k=>slot_field_maximal_threshold base A mA F mF dj co st mE k
  exact ⟨mb,cb,fun E mE k=>(all E mE k).trans (ht E mE k),
    fun _ mc cc h=>field_track_sizes_unique base A mb mc cb cc ht
      (fun E mE k=>(all E mE k).symm.trans (h E mE k)),
    fun chooseQ=>slotField_infinite_on_positive_repeated base A F dj (fun j=>liftCopies j (chooseQ _ j.2))⟩

#print axioms intrinsicTypeBand_eq_selected_original_bank
#print axioms original_bank_has_fibre_deck
#print axioms original_intrinsic_field_of_partition

def SourcePositiveL1_equiv_same_band {J : Type*} (G : I→Measure S) (R : J→Measure S)
    (h : ∀ w : Measure S,IsFiniteMeasure w→(CountablyGeneratedAC G w ↔ CountablyGeneratedAC R w)) :
    SourcePositiveL1 G≃SourcePositiveL1 R where
  toFun m := ⟨m.1,m.2.1,(h m.1 m.2.1).mp m.2.2⟩
  invFun m := ⟨m.1,m.2.1,(h m.1 m.2.1).mpr m.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

def MarkedPositiveCoordinates_change_source {J K : Type*} {Z : K→Type*} [∀ k,MeasurableSpace (Z k)]
    (G : I→Measure S) (R : J→Measure S)
    (h : ∀ w : Measure S,IsFiniteMeasure w→(CountablyGeneratedAC G w ↔ CountablyGeneratedAC R w))
    (ν : ∀ k,Measure (Z k)) (q : ∀ k,Z k→Y)
    (L : MarkedPositiveCoordinates R ν p q) : MarkedPositiveCoordinates G ν p q where
  equiv := (SourcePositiveL1_equiv_same_band G R h).trans L.equiv
  source_measurable := L.source_measurable
  target_measurable := L.target_measurable
  add u v := by
    let C := SourcePositiveL1_equiv_same_band G R h
    change (L.equiv (C (u.add v))).1=(L.equiv (C u)).1+(L.equiv (C v)).1
    have he : C (u.add v)=(C u).add (C v) := Subtype.ext rfl
    rw [he]
    exact L.add _ _
  smul c u := by
    let C := SourcePositiveL1_equiv_same_band G R h
    change (L.equiv (C (u.smul c))).1=c • (L.equiv (C u)).1
    have he : C (u.smul c)=(C u).smul c := Subtype.ext rfl
    rw [he]
    exact L.smul c _
  marked u := L.marked (SourcePositiveL1_equiv_same_band G R h u)
  disjoint u v := L.disjoint (SourcePositiveL1_equiv_same_band G R h u)
    (SourcePositiveL1_equiv_same_band G R h v)

abbrev FullCanonicalSlot := Σ _κ : Cardinal.{u},CanonicalCardinalSlot.{u}

def canonicalRefOnOriginalBase (base : Measure Y) (b : Cardinal.{u}→Y→Cardinal.{u})
    (laws : ∀ κ,Measure (FibreOfCardinal κ)) (i : FullCanonicalSlot.{u}) :
    Measure (Y×FibreOfCardinal i.1) :=
  (base.restrict {x | b i.1 x=i.2.1}).prod (laws i.1)

set_option maxHeartbeats 1700000 in
theorem original_canonical_marked_positive (G : I→Measure S) [IsFiniteMeasure base]
    (P : OriginalFibreBank p hp base) (D : OriginalFibreDeck P)
    (hP : ∀ w : Measure S,IsFiniteMeasure w→(CountablyGeneratedAC G w↔CountablyGeneratedAC P.row w))
    (F : Cardinal.{u}→ℕ→Set Y) (mF : ∀ κ n,MeasurableSet (F κ n))
    (dj : ∀ κ,Pairwise (Disjoint on F κ)) (co : ∀ κ,base (⋃ n,F κ n)ᶜ=0)
    (st : ∀ κ n,StableCount base (fun j : fibreTypeSlot P κ=>P.domain j.1) (F κ n)) :
    let b (κ : Cardinal.{u}) := slotField base (fun j : fibreTypeSlot P κ=>P.domain j.1) (F κ)
    Nonempty (MarkedPositiveCoordinates G (canonicalRefOnOriginalBase base b D.laws) p (fun _=>Prod.fst)) := by
  classical
  let A (κ : Cardinal.{u}) (i : fibreTypeSlot P κ) := P.domain i.1
  let b (κ : Cardinal.{u}) := slotField base (A κ) (F κ)
  let B (κ : Cardinal.{u}) (i : CanonicalCardinalSlot.{u}) : Set Y := {x | b κ x=i.1}
  let J := Σ κ : Cardinal.{u},fibreTypeSlot P κ
  let old (q : J) := q.2.1
  let r (i : J) := P.row (old i)
  let ν (i : J) := (base.restrict (A i.1 i.2)).prod (D.laws i.1)
  let _ : ∀ i,IsFiniteMeasure (r i) := fun i=>P.finite (old i)
  let f (i : J) (x : S) := (p x,D.read i.1 i.2 x)
  have oj : Injective old := by
    intro a b h
    have he : a.1=b.1 := a.2.2.symm.trans ((congrArg P.type h).trans b.2.2)
    apply Sigma.ext he
    cases a with
    | mk κ j =>
      cases b with
      | mk θ k =>
        dsimp only at he
        subst θ
        exact heq_of_eq (Subtype.ext h)
  let C : ActualPrincipalChartBank r ν p (fun _=>Prod.fst) :=
    ⟨fun i j h=>P.disjoint (fun e=>h (oj e)),f,fun i=>hp.prodMk (D.readable _ _),
      fun i=>D.complete _ _,fun i=>D.output _ _,hp,fun _=>measurable_fst,fun _=>rfl⟩
  obtain ⟨L,_⟩ := actual_principal_marked_coordinates r ν p (fun _=>Prod.fst) C
  have tail (w : Measure S) (hw : IsFiniteMeasure w) :
      CountablyGeneratedAC G w↔CountablyGeneratedAC r w :=
    (hP w hw).trans ⟨fun h=>h.of_generators (fun j=>CountablyGeneratedAC.generator r ⟨P.type j,⟨j,rfl⟩⟩),
      fun h=>h.of_generators (fun j=>CountablyGeneratedAC.generator P.row (old j))⟩
  let L' := MarkedPositiveCoordinates_change_source G r tail ν (fun _=>Prod.fst) L
  let matrices (κ : Cardinal.{u}) : RectangularMarkedMatrix base (A κ) (B κ) :=
    (Classical.choice (canonical_full_rectangular_matrix base (A κ)
      (fun i=>P.measurable_domain i.1) (F κ) (mF κ) (dj κ) (co κ) (st κ))).rev
  let _ : ∀ κ,IsProbabilityMeasure (D.laws κ) := D.prob
  obtain ⟨R⟩ := block_rectangular_marked_reindex base A B D.laws matrices
  exact ⟨R.after L' (fun _=>measurable_fst)⟩

theorem band_cardinal_all_types_agree (P : OriginalFibreBank p hp base)
    (G : I→Measure S)
    (hP : ∀ w : Measure S,IsFiniteMeasure w→(CountablyGeneratedAC G w↔CountablyGeneratedAC P.row w))
    (w : Measure S) (hw : IsFiniteMeasure w) :
    CountablyGeneratedAC G w ↔ CountablyGeneratedAC
      (fun j : IntrinsicGeneratedTypeFamily p G (fun κ=>0≤κ)=>j.1) w := by
  let J := {j : P.slots // (0 : Cardinal.{u})≤P.type j}
  let R (j : J) := P.row j.1
  exact (hP w hw).trans ((show CountablyGeneratedAC P.row w↔CountablyGeneratedAC R w from
    ⟨fun h=>h.of_generators (fun j=>CountablyGeneratedAC.generator R ⟨j,bot_le⟩),
     fun h=>h.of_generators (fun j=>CountablyGeneratedAC.generator P.row j.1)⟩).trans
    (intrinsicTypeBand_eq_selected_original_bank G P hP (fun κ=>0≤κ) w))

#print axioms original_canonical_marked_positive
#print axioms band_cardinal_all_types_agree

theorem finite_singular_observable_carriers {J : Type*} [Countable J]
    (ρ : J→Measure S) (hd : Pairwise (fun i j=>(ρ i).MutuallySingular (ρ j))) :
    ∃ A : J→Set S,(∀ i,MeasurableSet (A i)) ∧ Pairwise (fun i j=>Disjoint (A i) (A j)) ∧
      ∀ i,ρ i (A i)ᶜ=0 := by
  classical
  let V (i : J) (j : {j : J // j≠i}) := (hd j.2).nullSet
  let B (i : J) := ⋂ j : {j : J // j≠i},V i j
  have mB (i : J) : MeasurableSet (B i) := MeasurableSet.iInter fun j=>(hd j.2).measurableSet_nullSet
  have bfull (i : J) : ρ i (B i)ᶜ=0 := by
    rw [show (B i)ᶜ=⋃ j : {j : J // j≠i},(V i j)ᶜ from compl_iInter _]
    exact measure_iUnion_null fun j=>(hd j.2).measure_compl_nullSet
  have bz {i j : J} (h : i≠j) : ρ i (B j)=0 :=
    measure_mono_null (iInter_subset _ (⟨i,h⟩ : {j' : J // j'≠j})) (hd h).measure_nullSet
  let A (i : J) := B i \ ⋃ j : {j : J // j≠i},B j
  refine ⟨A,fun i=>(mB i).diff (MeasurableSet.iUnion fun j=>mB j.1),?_,?_⟩
  · intro i j h
    exact disjoint_left.mpr (fun x hx hy=>hx.2 (mem_iUnion.mpr ⟨⟨j,h.symm⟩,hy.1⟩))
  · intro i
    have e : (A i)ᶜ=(B i)ᶜ∪⋃ j : {j : J // j≠i},B j := by
      change ((B i) \ ⋃ j : {j : J // j≠i},B j)ᶜ=(B i)ᶜ∪⋃ j : {j : J // j≠i},B j
      rw [Set.compl_sdiff,union_comm]
    rw [e]
    exact measure_union_null (bfull i) (measure_iUnion_null fun j=>bz j.2.symm)

theorem actualBandRowSizes_nat_iff_fin_family (G : I→Measure S) (E : Set Y) (n : ℕ) :
    (n : Cardinal.{u})∈actualBandRowSizes p base G E ↔
      ∃ ρ : Fin n→Measure S,(∀ j,IsFiniteMeasure (ρ j) ∧
        CountablyGeneratedAC G (ρ j) ∧ (ρ j).map p=base.restrict E) ∧
        Pairwise (fun i j=>(ρ i).MutuallySingular (ρ j)) := by
  have m : #(ULift.{u} (Fin n))=(n : Cardinal.{u}) := by
    rw [Cardinal.mk_uLift,Cardinal.mk_fin,Cardinal.lift_natCast]
  constructor
  · rintro ⟨T,r,e,h,hd⟩
    obtain ⟨f : ULift.{u} (Fin n)≃T⟩ := Cardinal.eq.mp (m.trans e.symm)
    exact ⟨fun j=>r (f ⟨j⟩),fun _=>h _,fun _ _ hh=>hd (fun he=>hh (congrArg ULift.down (f.injective he)))⟩
  · rintro ⟨ρ,h,hd⟩
    exact ⟨ULift.{u} (Fin n),fun j=>ρ j.down,m,fun j=>h j.down,
      fun _ _ he=>hd (fun eq=>he ((Equiv.ulift : ULift.{u} (Fin n)≃Fin n).injective eq))⟩

include hp in
theorem original_cardinal_collapse_to_finite_rank (G : I→Measure S) [IsFiniteMeasure base]
    (c : Y→Cardinal.{u}) (mc : @Measurable Y Cardinal.{u} _ ⊤ c)
    (hc : ActualBandCardinalField p base G c) (n : ℕ) :
    ObservationRankLevel G p base {A | MeasurableSet A} n {x | (n : Cardinal.{u})≤c x} := by
  let T := {x | (n : Cardinal.{u})≤c x}
  have mT : MeasurableSet T := mc (t := {a | (n : Cardinal.{u})≤a}) trivial
  refine ⟨mT,fun E mE=>?_⟩
  constructor
  · intro hpos
    let B := E∩T
    have mB : MeasurableSet B := mE.inter mT
    have hz : base (B\{x | (n : Cardinal.{u})≤c x})=0 := by
      rw [Set.sdiff_eq_empty.mpr (inter_subset_right : B⊆T)]; exact measure_empty
    obtain ⟨ρ,hρ,dρ⟩ := (actualBandRowSizes_nat_iff_fin_family (p := p) (base := base) G B n).mp
      ((hc B mB _).mpr hz)
    obtain ⟨A,mA,dA,hA⟩ := finite_singular_observable_carriers ρ dρ
    exact ⟨B,inter_subset_left,mB,hpos,A,mA,dA,fun j=>⟨ρ j,⟨(hρ j).2.1,(hρ j).2.2⟩,hA j⟩⟩
  · rintro ⟨B,hB,mB,bB,A,mA,dA,R⟩
    choose ρ hρ hA using R
    have finite (j : Fin n) : IsFiniteMeasure (ρ j) :=
      measure_solidHull_finite hp ((hρ j).2.trans_le Measure.restrict_le_self)
    have ds {i j : Fin n} (h : i≠j) : (ρ i).MutuallySingular (ρ j) :=
      ⟨(A i)ᶜ,(mA i).compl,hA i,by
        rw [compl_compl]; exact measure_mono_null (disjoint_left.mp (dA h)) (hA j)⟩
    have yes := (actualBandRowSizes_nat_iff_fin_family (p := p) (base := base) G B n).mpr
      ⟨ρ,fun j=>⟨finite j,(hρ j).1,(hρ j).2⟩,fun _ _ h=>ds h⟩
    have null := (hc B mB _).mp yes
    have inc : B⊆(E∩T)∪(B\T) := fun x hx=>by
      by_cases ht : x∈T
      · exact mem_union_left _ ⟨hB hx,ht⟩
      · exact mem_union_right _ ⟨hx,ht⟩
    by_contra hn
    exact bB.ne' (measure_mono_null inc (measure_union_null (nonpos_iff_eq_zero.mp (le_of_not_gt hn)) null))

structure PrintedLocalCardinalField {K : Type*} (p : S→Y) (base : Measure Y) (R : K→Measure S)
    (b : Y→Cardinal.{u}) : Prop where
  measurable : @Measurable Y Cardinal.{u} _ ⊤ b
  countable : (range b).Countable
  threshold : ActualBandCardinalField p base R b
  unique : ∀ c : Y→Cardinal.{u},@Measurable Y Cardinal.{u} _ ⊤ c→(range c).Countable→
    ActualBandCardinalField p base R c→b=ᵐ[base] c
  maximum : ∀ E : Set Y,MeasurableSet E→base E≠0→
    ∃ k : Cardinal.{u},IsLeast {j | base (E∩{x | b x=j})≠0} k ∧
      IsGreatest (actualBandRowSizes p base R E) k
  largest : ∀ k : Cardinal.{u},MeasurableSet {x | k≤b x} ∧ k∈actualBandRowSizes p base R {x | k≤b x} ∧
    ∀ E : Set Y,MeasurableSet E→k∈actualBandRowSizes p base R E→base (E\{x | k≤b x})=0

theorem mkPrintedLocalCardinalField {K : Type*} (R : K→Measure S) (b : Y→Cardinal.{u})
    (mb : @Measurable Y Cardinal.{u} _ ⊤ b) (cb : (range b).Countable)
    (hb : ActualBandCardinalField p base R b)
    (hu : ∀ c : Y→Cardinal.{u},@Measurable Y Cardinal.{u} _ ⊤ c→(range c).Countable→
      ActualBandCardinalField p base R c→b=ᵐ[base] c) :
    PrintedLocalCardinalField p base R b :=
  ⟨mb,cb,hb,hu,actualBandCardinalField_max p base R b cb hb,actualBandCardinalField_largest_patch p base R b mb hb⟩

theorem slotField_nonzero_implies_populated_type (P : OriginalFibreBank p hp base)
    (κ : Cardinal.{u}) (F : ℕ→Set Y) (x : Y)
    (h : 0<slotField base (fun j : fibreTypeSlot P κ=>P.domain j.1) F x) :
    Nonempty (fibreTypeSlot P κ) := by
  classical
  by_contra empty
  let _ : IsEmpty (fibreTypeSlot P κ) := not_nonempty_iff.mp empty
  by_cases et : ∃ n : ℕ,x∈F n
  · rw [slotField,dite_eq_left et] at h
    have H : patchCount base (fun j : fibreTypeSlot P κ=>P.domain j.1) (F (Nat.find et))=0 :=
      Cardinal.mk_eq_zero _
    exact h.ne' H
  · simp only [slotField,dite_eq_right et,lt_self_iff_false] at h

set_option maxHeartbeats 3000000 in
/-- The original §11.4.1: cardinal fields on the literal observable base,
their sharp full-row threshold for the intrinsic exact-type and supertype
bands, and one marked real-linear lattice isometry onto the signed
countably supported summable coordinate body. -/
theorem printed_11_4_1_local_multiplicities (p : S→Y) (hp : Measurable p)
    (base : Measure Y) [IsFiniteMeasure base] (G : I→Measure S) [Nonempty I]
    [∀ i,IsFiniteMeasure (G i)] (hG : ∀ i,(G i).map p=base) :
    ∃ b c : Cardinal.{u}→Y→Cardinal.{u},
      (∀ κ,PrintedLocalCardinalField p base
        (fun j : IntrinsicGeneratedTypeFamily p G (fun a=>a=κ)=>j.1) (b κ)) ∧
      (∀ κ,PrintedLocalCardinalField p base
        (fun j : IntrinsicGeneratedTypeFamily p G (fun a=>κ≤a)=>j.1) (c κ)) ∧
      (∀ κ,0<κ→∀ x,0<b κ x→ℵ₀≤b κ x) ∧
      (∀ n : ℕ,ObservationRankLevel G p base {A | MeasurableSet A} n
        {x | (n : Cardinal.{u})≤c 0 x}) ∧
      ∃ laws : ∀ κ,Measure (FibreOfCardinal κ),
        (∀ κ,IsProbabilityMeasure (laws κ)) ∧
        (∀ κ,(∃ x,0<b κ x)→(RelativeFibreShape.ofCardinal κ).Fair (laws κ)) ∧
        ∃ U : Submodule ℝ (∀ i : FullCanonicalSlot.{u},SignedMeasure (Y×FibreOfCardinal i.1)),
          (∀ γ,γ∈U ↔ signedCoordinateL1 (canonicalRefOnOriginalBase base b laws) γ) ∧
          ∃ e : signedGeneratedBand G≃ₗ[ℝ] U,
            (∀ s t,(∀ i,(e s).1 i≤(e t).1 i)↔s.1≤t.1) ∧
            (∀ s,(∑' i,((e s).1 i).totalVariation univ)=s.1.totalVariation univ) ∧
            (∀ s E,MeasurableSet E→s.1 (p⁻¹' E)=
              ((∑' i,(((e s).1 i).toJordanDecomposition.posPart.map Prod.fst) E).toReal)-
              ((∑' i,(((e s).1 i).toJordanDecomposition.negPart.map Prod.fst) E).toReal)) := by
  classical
  obtain ⟨P,hP⟩ := actual_original_fibre_bank p hp base G hG
  obtain ⟨D⟩ := original_bank_has_fibre_deck P
  let small (κ : Cardinal.{u}) (j : fibreTypeSlot P κ) := P.domain j.1
  let broad (κ : Cardinal.{u}) (j : {j : P.slots // κ≤P.type j}) := P.domain j.1
  have pF (κ : Cardinal.{u}) :
      ∃ F : ℕ→Set Y,(∀ n,MeasurableSet (F n)) ∧ Pairwise (Disjoint on F) ∧
        base (⋃ n,F n)ᶜ=0 ∧ ∀ n,StableCount base (small κ) (F n) := by
    obtain ⟨F,mF,_,dj,co,st⟩ := stable_count_partition base (small κ) univ MeasurableSet.univ
    exact ⟨F,mF,dj,by simpa only [compl_eq_univ_sdiff] using co,st⟩
  have pG (κ : Cardinal.{u}) :
      ∃ F : ℕ→Set Y,(∀ n,MeasurableSet (F n)) ∧ Pairwise (Disjoint on F) ∧
        base (⋃ n,F n)ᶜ=0 ∧ ∀ n,StableCount base (broad κ) (F n) := by
    obtain ⟨F,mF,_,dj,co,st⟩ := stable_count_partition base (broad κ) univ MeasurableSet.univ
    exact ⟨F,mF,dj,by simpa only [compl_eq_univ_sdiff] using co,st⟩
  choose F mF djF coF stF using pF
  choose M mM djM coM stM using pG
  let b (κ : Cardinal.{u}) := slotField base (small κ) (F κ)
  let c (κ : Cardinal.{u}) := slotField base (broad κ) (M κ)
  have certB (κ : Cardinal.{u}) := original_intrinsic_field_of_partition G P D hP (fun a=>a=κ)
    (F κ) (mF κ) (djF κ) (coF κ) (stF κ)
  have certC (κ : Cardinal.{u}) := original_intrinsic_field_of_partition G P D hP (fun a=>κ≤a)
    (M κ) (mM κ) (djM κ) (coM κ) (stM κ)
  have rank0 : ActualBandCardinalField p base G (c 0) := fun E mE k=>by
    rw [actualBandRowSizes_eq_of_band p base G
      (fun j : IntrinsicGeneratedTypeFamily p G (fun κ=>0≤κ)=>j.1) (band_cardinal_all_types_agree P G hP) E]
    exact (certC 0).2.2.1 E mE k
  obtain ⟨L⟩ := original_canonical_marked_positive G P D hP F mF djF coF stF
  refine ⟨b,c,?_,?_,?_,?_,D.laws,D.prob,?_,LinearMap.range L.signedCoordinates,
    L.signedCoordinates_range,L.signedCoordinateEquiv,?_,?_,?_⟩
  · intro κ
    exact mkPrintedLocalCardinalField _ _ (certB κ).1 (certB κ).2.1 (certB κ).2.2.1 (certB κ).2.2.2.1
  · intro κ
    exact mkPrintedLocalCardinalField _ _ (certC κ).1 (certC κ).2.1 (certC κ).2.2.1 (certC κ).2.2.2.1
  · intro κ pκ
    exact (certB κ).2.2.2.2 (fun a e=>e.symm ▸ pκ)
  · exact original_cardinal_collapse_to_finite_rank (hp := hp) G (c 0) (certC 0).1 rank0
  · rintro κ ⟨x,hx⟩
    exact D.fair_on_type κ (slotField_nonzero_implies_populated_type P κ (F κ) x hx)
  · exact L.signedCoordinates_order
  · exact L.signedCoordinates_variation
  · exact L.signedCoordinates_mark

#print axioms printed_11_4_1_local_multiplicities

end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
