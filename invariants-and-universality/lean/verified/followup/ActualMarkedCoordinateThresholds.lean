module
public import MarkedSignedCoordinateL1
public import MeasureGeometry
public import LocalMultiplicityIntegrated

@[expose] public section

open Set Function MeasureTheory
open scoped ENNReal NNReal Cardinal
namespace InvariantsAndUniversality.MeasureGeometry

noncomputable section
open InvariantsAndUniversality.MeasureExtensions
variable {S Y I : Type*} [MeasurableSpace S] [MeasurableSpace Y]
variable {Z : I→Type*} [∀ i,MeasurableSpace (Z i)]

theorem finite_sum_has_coordinate_separation (r : I→Measure S)
    (hd : Pairwise (fun i j=>(r i).MutuallySingular (r j))) {u v : I→Measure S}
    [IsFiniteMeasure (Measure.sum u)] [IsFiniteMeasure (Measure.sum v)]
    (hu : ∀ i,u i≪r i) (hv : ∀ i,v i≪r i)
    (hs : ∀ i,(u i).MutuallySingular (v i)) :
    (Measure.sum u).MutuallySingular (Measure.sum v) := by
  have gu := CountablyGeneratedAC.sum_of_finite (G := u) (fun i=>CountablyGeneratedAC.generator u i)
  have gv := CountablyGeneratedAC.sum_of_finite (G := v) (fun i=>CountablyGeneratedAC.generator v i)
  exact gu.singular_of_each (fun i=>(gv.singular_of_each (fun j=>by
    by_cases he : i=j
    · subst j; exact (hs i).symm
    · exact ((hd he).mono_ac (hu i) (hv j)).symm)).symm)

theorem principal_row_piece_of_finite_coord_sum (r : I→Measure S) [∀ i,IsFiniteMeasure (r i)]
    (hd : Pairwise (fun i j=>(r i).MutuallySingular (r j))) (u : I→Measure S)
    [IsFiniteMeasure (Measure.sum u)] (hu : ∀ i,u i≪r i) (i : I) :
    principalRowPiece r (Measure.sum u) i=u i := by
  classical
  let v (j : I) := if j=i then 0 else u j
  have hs : u i+Measure.sum v=Measure.sum u := by
    refine Measure.ext fun A mA=>?_
    rw [Measure.add_apply,Measure.sum_apply v mA,Measure.sum_apply u mA]
    have e : (fun j=>u j A)=(fun j=>(if j=i then u i A else 0)+v j A) := by
      funext j
      by_cases he : j=i
      · subst j; simp [v]
      · simp [v,he]
    have h : (∑' j : I,if j=i then u i A else 0)=u i A := by
      rw [tsum_eq_single i]
      · simp
      · intro b hb; simp [hb]
    rw [e,ENNReal.tsum_add,h]
  let _ : IsFiniteMeasure (Measure.sum v) := isFiniteMeasure_of_le (Measure.sum u)
    ((Measure.le_add_left le_rfl).trans_eq hs)
  change finiteBandPart (fun _ : Unit=>r i) (Measure.sum u)=u i
  refine finiteBandPart_eq_of_split _ hs
    ((CountablyGeneratedAC.generator (fun _ : Unit=>r i) ()).trans_ac (hu i)) (fun _=>?_ )
  exact (CountablyGeneratedAC.sum_of_finite (G := v) (fun j=>CountablyGeneratedAC.generator v j)).singular_of_each
    (fun j=>by
      by_cases he : j=i
      · simp only [v,ite_eq_left he]; exact Measure.MutuallySingular.zero_left
      · simp only [v,ite_eq_right he]; exact (hd he).mono_ac (hu j) .rfl)

theorem map_singular_with_event_trace {T : Type*} [MeasurableSpace T]
    {f : S→T} (mf : Measurable f) {r a b : Measure S} (ht : EventTrace f r)
    (ha : a≪r) (hb : b≪r) :
    (a.map f).MutuallySingular (b.map f) ↔ a.MutuallySingular b := by
  constructor
  · rintro ⟨V,mV,hV,hV'⟩
    exact ⟨f⁻¹'V,mf mV,(Measure.map_apply mf mV).symm ▸ hV,
      preimage_compl ▸ ((Measure.map_apply mf mV.compl).symm ▸ hV')⟩
  · rintro ⟨C,mC,hC,hC'⟩
    obtain ⟨V,mV,eq⟩ := ht C mC
    have eq' : Cᶜ =ᵐ[r] (f⁻¹'V)ᶜ :=
      eq.mono (fun _ h=>propext (not_congr (Iff.of_eq h)))
    refine ⟨V,mV,?_,?_⟩
    · rw [Measure.map_apply mf mV,← measure_congr (ha.ae_le eq)]
      exact hC
    · rw [Measure.map_apply mf mV.compl,preimage_compl,← measure_congr (hb.ae_le eq')]
      exact hC'

structure ActualPrincipalChartBank (r : I→Measure S) (ν : ∀ j,Measure (Z j))
    (p : S→Y) (q : ∀ j,Z j→Y) where
  disjoint : Pairwise (fun i j=>(r i).MutuallySingular (r j))
  read : ∀ i,S→Z i
  read_measurable : ∀ i,Measurable (read i)
  read_complete : ∀ i,EventTrace (read i) (r i)
  actual_law : ∀ i,(r i).map (read i)=ν i
  p_measurable : Measurable p
  q_measurable : ∀ i,Measurable (q i)
  mark_factors : ∀ i,q i∘read i=p

set_option maxHeartbeats 1800000 in
theorem actual_principal_marked_coordinates (r : I→Measure S) [∀ i,IsFiniteMeasure (r i)]
    (ν : ∀ j,Measure (Z j)) (p : S→Y) (q : ∀ j,Z j→Y) (C : ActualPrincipalChartBank r ν p q) :
    ∃ P : MarkedPositiveCoordinates r ν p q,
      ∀ (μ : SourcePositiveL1 r),
        let _ := μ.2.1
        ∀ j,(P.equiv μ).1 j=(principalRowPiece r μ.1 j).map (C.read j) := by
  classical
  let toP (μ : SourcePositiveL1 r) (j : I) : Measure (Z j) :=
    @Measure.map S (Z j) _ _ (C.read j) (let _ := μ.2.1; principalRowPiece r μ.1 j)
  have toMass (μ : SourcePositiveL1 r) : (∑' i,toP μ i univ)=μ.1 univ := by
    let _ := μ.2.1
    simp_rw [toP,Measure.map_apply (C.read_measurable _) MeasurableSet.univ,preimage_univ]
    rw [← Measure.sum_apply _ MeasurableSet.univ,principalRowPieces_sum r C.disjoint _ μ.2.2]
  let F (μ : SourcePositiveL1 r) : CoordinatePositiveL1 ν := by
    let _ := μ.2.1
    refine ⟨toP μ,fun j=>?_,(toMass μ).symm ▸ measure_ne_top _ _⟩
    change (principalRowPiece r μ.1 j).map (C.read j)≪ν j
    rw [← C.actual_law j]
    exact (principalRowPiece_AC r _ j).map (C.read_measurable j)
  let pull (w : CoordinatePositiveL1 ν) (j : I) : Measure S :=
    (r j).withDensity (((w.1 j).rnDeriv (ν j))∘C.read j)
  have hPull (w : CoordinatePositiveL1 ν) (j : I) : pull w j≪r j :=
    withDensity_absolutelyContinuous _ _
  have pMap (w : CoordinatePositiveL1 ν) (j : I) : (pull w j).map (C.read j)=w.1 j := by
    let _ : IsFiniteMeasure (ν j) := (C.actual_law j) ▸ inferInstanceAs (IsFiniteMeasure ((r j).map (C.read j)))
    let _ : IsFiniteMeasure (w.1 j) := ⟨lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top w.2.2
      (ENNReal.le_tsum (f := fun i=>w.1 i univ) j))⟩
    change ((r j).withDensity (((w.1 j).rnDeriv (ν j))∘C.read j)).map (C.read j)=w.1 j
    let d := (w.1 j).rnDeriv (ν j)
    have md : Measurable d := Measure.measurable_rnDeriv _ _
    have mf := C.read_measurable j
    calc
      _=((r j).map (C.read j)).withDensity d := by
        refine Measure.ext fun U mU=>?_
        rw [Measure.map_apply mf mU,withDensity_apply _ (mf mU),
          withDensity_apply _ mU,Measure.restrict_map mf mU,lintegral_map md mf]
        rfl
      _=w.1 j := by
        rw [C.actual_law j]
        exact Measure.withDensity_rnDeriv_eq _ _ (w.2.1 j)
  have pFin (w : CoordinatePositiveL1 ν) : IsFiniteMeasure (Measure.sum (pull w)) := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have e (j : I) : pull w j univ=w.1 j univ := by
      rw [← pMap w j,Measure.map_apply (C.read_measurable j) MeasurableSet.univ,preimage_univ]
    simp only [e]
    exact lt_top_iff_ne_top.mpr w.2.2⟩
  let B (w : CoordinatePositiveL1 ν) : SourcePositiveL1 r := by
    let _ := pFin w
    exact ⟨Measure.sum (pull w),pFin w,CountablyGeneratedAC.sum_of_finite
      (fun i=>(CountablyGeneratedAC.generator r i).trans_ac (hPull w i))⟩
  have left (μ : SourcePositiveL1 r) : B (F μ)=μ := by
    let _ := μ.2.1
    apply Subtype.ext
    change Measure.sum (pull (F μ))=μ.1
    have e (j : I) : pull (F μ) j=principalRowPiece r μ.1 j :=
      eq_of_eventTrace_of_ac_of_map_eq (C.read_measurable j) (C.read_complete j)
        (hPull (F μ) j) (principalRowPiece_AC r μ.1 j) (pMap (F μ) j)
    exact (congrArg Measure.sum (funext e)).trans (principalRowPieces_sum r C.disjoint μ.1 μ.2.2)
  have right (w : CoordinatePositiveL1 ν) : F (B w)=w := by
    let _ := pFin w
    apply Subtype.ext
    funext j
    change (principalRowPiece r (Measure.sum (pull w)) j).map (C.read j)=_
    rw [principal_row_piece_of_finite_coord_sum r C.disjoint (pull w) (hPull w) j,pMap]
  let E : SourcePositiveL1 r≃CoordinatePositiveL1 ν := ⟨F,B,left,right⟩
  have hmark (μ : SourcePositiveL1 r) : Measure.sum (fun j=>((F μ).1 j).map (q j))=μ.1.map p := by
    let _ := μ.2.1
    change Measure.sum (fun j=>((principalRowPiece r μ.1 j).map (C.read j)).map (q j))=_
    simp_rw [Measure.map_map (C.q_measurable _) (C.read_measurable _),C.mark_factors]
    rw [← Measure.map_sum C.p_measurable.aemeasurable,principalRowPieces_sum r C.disjoint _ μ.2.2]
  have had (μ η : SourcePositiveL1 r) : (F (μ.add η)).1=(F μ).1+(F η).1 := by
    let _ := μ.2.1
    let _ := η.2.1
    funext j
    change (finiteBandPart (fun _ : Unit=>r j) (μ.1+η.1)).map (C.read j)=_
    rw [finiteBandPart_add,Measure.map_add _ _ (C.read_measurable j)]
    rfl
  have hsm (c : ℝ≥0) (μ : SourcePositiveL1 r) : (F (μ.smul c)).1=c • (F μ).1 := by
    let _ := μ.2.1
    funext j
    change (finiteBandPart (fun _ : Unit=>r j) (c • μ.1)).map (C.read j)=_
    rw [finiteBandPart_smul_nnreal,Measure.map_smul _ (C.read_measurable j).aemeasurable]
    rfl
  have hsep (μ η : SourcePositiveL1 r) :
      μ.1.MutuallySingular η.1 ↔ ∀ j,((F μ).1 j).MutuallySingular ((F η).1 j) := by
    let _ := μ.2.1
    let _ := η.2.1
    have e (j : I) := map_singular_with_event_trace (C.read_measurable j) (C.read_complete j)
      (principalRowPiece_AC r μ.1 j) (principalRowPiece_AC r η.1 j)
    refine ⟨fun h j=>(e j).2 (h.mono (finiteBandPart_le _ _) (finiteBandPart_le _ _)),fun h=>?_⟩
    let u := principalRowPiece r μ.1
    let v := principalRowPiece r η.1
    have hu : Measure.sum u=μ.1 := principalRowPieces_sum r C.disjoint μ.1 μ.2.2
    have hv : Measure.sum v=η.1 := principalRowPieces_sum r C.disjoint η.1 η.2.2
    let _ : IsFiniteMeasure (Measure.sum u) := hu.symm ▸ μ.2.1
    let _ : IsFiniteMeasure (Measure.sum v) := hv.symm ▸ η.2.1
    exact hu ▸ hv ▸ finite_sum_has_coordinate_separation r C.disjoint
      (principalRowPiece_AC r μ.1) (principalRowPiece_AC r η.1) (fun j=>(e j).mp (h j))
  exact ⟨⟨E,C.p_measurable,C.q_measurable,had,hsm,hmark,hsep⟩,fun _ _=>rfl⟩

#print axioms actual_principal_marked_coordinates
open InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
universe u

def actualBandRowSizes {S Y I : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    (p : S→Y) (base : Measure Y) (r : I→Measure S) (E : Set Y) : Set Cardinal.{u} :=
  {k | ∃ (T : Type u) (row : T→Measure S),#T=k ∧
    (∀ j,IsFiniteMeasure (row j) ∧ CountablyGeneratedAC r (row j) ∧ (row j).map p=base.restrict E) ∧
    Pairwise (fun i j=>(row i).MutuallySingular (row j))}

def ActualBandCardinalField {S Y I : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    (p : S→Y) (base : Measure Y) (r : I→Measure S) (b : Y→Cardinal.{u}) : Prop :=
  ∀ E : Set Y,MeasurableSet E→∀ k : Cardinal.{u},
    k∈actualBandRowSizes p base r E ↔ base (E\{x | k≤b x})=0

theorem actualBandRowSizes_eq_of_band {S Y I J : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    (p : S→Y) (base : Measure Y) (r : I→Measure S) (R : J→Measure S)
    (e : ∀ w : Measure S,IsFiniteMeasure w→(CountablyGeneratedAC r w ↔ CountablyGeneratedAC R w))
    (E : Set Y) : actualBandRowSizes.{u} p base r E=actualBandRowSizes.{u} p base R E := by
  ext k
  constructor
  · rintro ⟨T,w,h,hw,d⟩
    exact ⟨T,w,h,fun j=>⟨(hw j).1,(e _ (hw j).1).mp (hw j).2.1,(hw j).2.2⟩,d⟩
  · rintro ⟨T,w,h,hw,d⟩
    exact ⟨T,w,h,fun j=>⟨(hw j).1,(e _ (hw j).1).mpr (hw j).2.1,(hw j).2.2⟩,d⟩

theorem markedCoordinate_row_sizes {S Y I : Type*} {J : Type u}
    [MeasurableSpace S] [MeasurableSpace Y] {Z : J→Type*} [∀ j,MeasurableSpace (Z j)]
    (p : S→Y) (base : Measure Y) [IsFiniteMeasure base] (r : I→Measure S)
    (A : J→Set Y) (ν : ∀ j,Measure (Z j))
    (L : MarkedPositiveCoordinates r (fun j=>(base.restrict (A j)).prod (ν j))
      p (fun _=>Prod.fst)) (E : Set Y) :
    actualBandRowSizes p base r E=productRowSizes base A Z ν E := by
  ext k
  constructor
  · rintro ⟨T,w,h,hw,d⟩
    let a (i : T) : SourcePositiveL1 r := ⟨w i,(hw i).1,(hw i).2.1⟩
    let R (i : T) : ProductBandRow base A Z ν E :=
      ⟨(L.equiv (a i)).1,(L.equiv (a i)).2.1,(L.marked (a i)).trans (hw i).2.2⟩
    exact ⟨T,R,h,fun i j hij=>(L.disjoint (a i) (a j)).mp (d hij)⟩
  · rintro ⟨T,w,h,d⟩
    let a (i : T) : CoordinatePositiveL1 (fun j=>(base.restrict (A j)).prod (ν j)) := by
      refine ⟨(w i).row,(w i).row_ac,?_⟩
      have e := congrArg (fun m : Measure Y=>m univ) (w i).marked_total
      rw [Measure.sum_apply _ MeasurableSet.univ] at e
      simp_rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at e
      exact e ▸ measure_ne_top _ _
    let u (i : T) := L.equiv.symm (a i)
    have he (i : T) : L.equiv (u i)=a i := L.equiv.apply_symm_apply _
    refine ⟨T,fun i=>(u i).1,h,fun i=>⟨(u i).2.1,(u i).2.2,?_⟩,?_⟩
    · have e := L.marked (u i)
      rw [he] at e
      exact e.symm.trans (w i).marked_total
    · intro i j hj
      apply (L.disjoint (u i) (u j)).2
      rw [he i,he j]
      exact d hj

theorem actualBandCardinalField_max {S Y I : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    (p : S→Y) (base : Measure Y) (r : I→Measure S) (b : Y→Cardinal.{u})
    (b_c : (range b).Countable) (h : ActualBandCardinalField p base r b)
    (E : Set Y) (mE : MeasurableSet E) (pE : base E≠0) :
    ∃ k : Cardinal.{u},IsLeast {j | base (E∩{x | b x=j})≠0} k ∧
      IsGreatest (actualBandRowSizes p base r E) k := by
  classical
  let B := {j : Cardinal.{u} | base (E∩{x | b x=j})≠0}
  let K := range b
  let _ : Countable K := b_c.to_subtype
  have cov : E=⋃ j : K,E∩{x | b x=j.1} := by
    ext x
    exact ⟨fun hx=>mem_iUnion.mpr ⟨⟨b x,mem_range_self x⟩,hx,rfl⟩,
      fun hx=>(mem_iUnion.mp hx).choose_spec.1⟩
  have nB : B.Nonempty := by
    by_contra hn
    have all (j : K) : base (E∩{x | b x=j.1})=0 := by
      by_contra hh
      exact hn ⟨j.1,hh⟩
    exact pE (cov.symm ▸ measure_iUnion_null all)
  obtain ⟨k,hk,least⟩ := WellFounded.has_min wellFounded_lt B nB
  have zm : base (E\{x | k≤b x})=0 := by
    apply measure_mono_null (t := ⋃ j : K,if j.1<k then E∩{x | b x=j.1} else ∅) ?_
      (measure_iUnion_null fun j=>by
        by_cases hlt : j.1<k
        · rw [ite_eq_left hlt]
          by_contra hne
          exact least j.1 hne hlt
        · rw [ite_eq_right hlt]; exact measure_empty)
    intro x hx
    have lt : b x<k := lt_of_not_ge hx.2
    exact mem_iUnion.mpr ⟨⟨b x,mem_range_self x⟩,by
      change x∈(if b x<k then E∩{y | b y=b x} else ∅)
      rw [ite_eq_left lt]; exact ⟨hx.1,rfl⟩⟩
  refine ⟨k,⟨hk, fun j hj=>le_of_not_gt (least j hj)⟩,⟨(h E mE k).mpr zm,?_⟩⟩
  intro j hj
  by_contra hh
  have nz := (h E mE j).mp hj
  have inc : E∩{x | b x=k}⊆E\{x | j≤b x} := fun x hx=>⟨hx.1,fun he=>hh (hx.2 ▸ he)⟩
  exact hk (measure_mono_null inc nz)

theorem actualBandCardinalField_largest_patch {S Y I : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    (p : S→Y) (base : Measure Y) (r : I→Measure S) (b : Y→Cardinal.{u})
    (mb : @Measurable Y Cardinal.{u} _ ⊤ b)
    (hb : ActualBandCardinalField p base r b) (k : Cardinal.{u}) :
    MeasurableSet {x | k≤b x} ∧ k∈actualBandRowSizes p base r {x | k≤b x} ∧
      ∀ E : Set Y,MeasurableSet E→k∈actualBandRowSizes p base r E→base (E\{x | k≤b x})=0 := by
  have hm : MeasurableSet {x | k≤b x} := mb (t := {c | k≤c}) trivial
  exact ⟨hm,(hb _ hm k).mpr (by rw [Set.sdiff_self]; exact measure_empty),
    fun E mE h=>(hb E mE k).mp h⟩

theorem slotField_infinite_on_positive_repeated {Y : Type*} [MeasurableSpace Y] {J : Type u}
    (base : Measure Y) (A : J→Set Y) (F : ℕ→Set Y) (dj : Pairwise (Disjoint on F))
    (hrepeat : ∀ j,∃ e : ℕ↪J,∀ n,A (e n)=A j) :
    ∀ x,0<slotField base A F x→ℵ₀≤slotField base A F x := by
  classical
  intro x hx
  obtain ⟨n,hn⟩ : ∃ n,x∈F n := by
    by_contra! hh
    have he : slotField base A F x=0 := by
      have hno : ¬∃ n : ℕ,x∈F n := fun ⟨n,hn⟩=>hh n hn
      simp only [slotField,dite_eq_right hno]
    exact hx.ne' he
  rw [slotField_eq_of_mem base A F dj hn] at hx ⊢
  let W := positiveSlots base A (F n)
  have ne : Nonempty W := by
    by_contra h
    let _ : IsEmpty W := not_nonempty_iff.mp h
    change 0<#W at hx
    simp only [Cardinal.mk_eq_zero W,lt_self_iff_false] at hx
  obtain ⟨j⟩ := ne
  obtain ⟨e,he⟩ := hrepeat j.1
  let f (n' : ℕ) : W := ⟨e n',by
    change base (F n∩A (e n'))≠0
    rw [he n']; exact j.2⟩
  have fi : Injective f := fun _ _ h=>e.injective (congrArg Subtype.val h)
  have hl : #(ULift.{u} ℕ)≤#W :=
    Cardinal.mk_le_of_injective (fi.comp (Equiv.ulift : ULift.{u} ℕ≃ℕ).injective)
  change ℵ₀≤#W
  simpa only [Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0] using hl

#print axioms markedCoordinate_row_sizes
#print axioms actualBandCardinalField_max
#print axioms slotField_infinite_on_positive_repeated

end
end InvariantsAndUniversality.MeasureGeometry
