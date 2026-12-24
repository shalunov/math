import PrintedPureBandFairProduct1173
import OriginalFibreMaharamRecovered
import Mathlib.MeasureTheory.Measure.MeasuredSets

open Set Filter Function MeasureTheory
open scoped ENNReal Cardinal symmDiff

namespace InvariantsAndUniversality.MeasureGeometry
open RelativeFairOrdinals
noncomputable section
universe u v
variable {Y : Type u} {I : Type v} [MeasurableSpace Y]

@[instance_reducible] def rawPureFairBaseField (Y : Type u) (I : Type v) [MeasurableSpace Y] :
    MeasurableSpace (Y × (I→Bool)) := MeasurableSpace.comap Prod.fst inferInstance

def rawPureFairBitEvent (i : I) : Set (Y × (I→Bool)) := {x | x.2 i = true}

@[instance_reducible] def rawPureFairCoordField (J : Set I) : MeasurableSpace (Y × (I→Bool)) :=
  BankField (rawPureFairBaseField Y I) (rawPureFairBitEvent '' J)

theorem rawPureFairCoordField_mono {J K : Set I} (h : J⊆K) :
    rawPureFairCoordField (Y:=Y) J ≤ rawPureFairCoordField K :=
  MeasurableSpace.generateFrom_mono (union_subset_union_right _ (image_mono h))

theorem rawPureFairCoordField_base (J : Set I) :
    rawPureFairBaseField Y I ≤ rawPureFairCoordField (Y:=Y) J :=
  fun _ h=>MeasurableSpace.measurableSet_generateFrom (Or.inl h)

theorem rawPureFairCoordField_bit {J : Set I} {i : I} (hi : i∈J) :
    RawMS (rawPureFairCoordField (Y:=Y) J) (rawPureFairBitEvent i) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨i,hi,rfl⟩)

theorem rawPureFairCoordField_univ :
    rawPureFairCoordField (Y:=Y) (univ : Set I) = rawPureProductSigma Y I := by
  classical
  apply le_antisymm
  · apply bankField_le
    · exact measurable_fst.comap_le
    · rintro _ ⟨i,_,rfl⟩
      change MeasurableSet ((fun x : Y × (I→Bool)=>x.2 i) ⁻¹' {true})
      exact ((measurable_pi_apply i).comp measurable_snd) trivial
  · change (rawPureFairBaseField Y I) ⊔ (MeasurableSpace.pi.comap Prod.snd) ≤ _
    rw [MeasurableSpace.pi,MeasurableSpace.comap_iSup]
    refine sup_le (rawPureFairCoordField_base _) (iSup_le fun i=>?_ )
    rw [MeasurableSpace.comap_comp]
    intro A hA
    obtain ⟨D,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    have h := rawPureFairCoordField_bit (Y:=Y) (Set.mem_univ i)
    by_cases hf : false∈D <;> by_cases ht : true∈D
    · have hD : D=univ := by ext b; cases b <;> simp [hf,ht]
      rw [hD,preimage_univ]
      exact @MeasurableSet.univ _ (rawPureFairCoordField (Y:=Y) (univ : Set I))
    · have hD : D={true}ᶜ := by ext b; cases b <;> simp [hf,ht]
      rw [hD,preimage_compl]
      exact h.compl
    · have hD : D={true} := by ext b; cases b <;> simp [hf,ht]
      rw [hD]
      exact h
    · have hD : D=∅ := by ext b; cases b <;> simp [hf,ht]
      rw [hD,preimage_empty]
      exact @MeasurableSet.empty _ (rawPureFairCoordField (Y:=Y) (univ : Set I))

@[instance_reducible] def RawPureCountableCoordinateField (Y : Type u) (I : Type v) [MeasurableSpace Y] :
    MeasurableSpace (Y × (I→Bool)) where
  MeasurableSet' E := ∃ J : Set I,J.Countable ∧ RawMS (rawPureFairCoordField (Y:=Y) J) E
  measurableSet_empty := ⟨∅,countable_empty,@MeasurableSet.empty _ (rawPureFairCoordField (Y:=Y) (∅ : Set I))⟩
  measurableSet_compl := fun _ ⟨J,hJ,hE⟩=>⟨J,hJ,hE.compl⟩
  measurableSet_iUnion := by
    classical
    intro E hE
    choose J hJ hm using hE
    refine ⟨⋃ n,J n,countable_iUnion hJ,?_⟩
    exact @MeasurableSet.iUnion _ _ (rawPureFairCoordField (Y:=Y) (⋃ n,J n)) _ _
      (fun n=>(rawPureFairCoordField_mono (subset_iUnion J n)) _ (hm n))

theorem rawPureFair_countable_support {E : Set (Y × (I→Bool))}
    (hE : RawMS (rawPureProductSigma Y I) E) :
    ∃ J : Set I,J.Countable ∧ RawMS (rawPureFairCoordField (Y:=Y) J) E := by
  rw [←rawPureFairCoordField_univ] at hE
  have hle : rawPureFairCoordField (Y:=Y) (univ : Set I) ≤ RawPureCountableCoordinateField Y I := by
    apply MeasurableSpace.generateFrom_le
    intro A hA
    rcases hA with hA|⟨i,_,rfl⟩
    · exact ⟨∅,countable_empty,(rawPureFairCoordField_base _) A hA⟩
    · exact ⟨{i},countable_singleton i,rawPureFairCoordField_bit (mem_singleton i)⟩
  exact hle E hE

def rawPureFiniteSupportSets (Y : Type u) (I : Type v) [MeasurableSpace Y] :
    Set (Set (Y × (I→Bool))) :=
  {E | ∃ J : Set I,J.Finite ∧ RawMS (rawPureFairCoordField (Y:=Y) J) E}

theorem rawPureFiniteSupportSets_ring : IsSetRing (rawPureFiniteSupportSets Y I) where
  empty_mem := ⟨∅,finite_empty,@MeasurableSet.empty _ (rawPureFairCoordField (Y:=Y) (∅ : Set I))⟩
  union_mem := by
    rintro A D ⟨J,hJ,hA⟩ ⟨K,hK,hD⟩
    exact ⟨J ∪ K,hJ.union hK,((rawPureFairCoordField_mono subset_union_left) A hA).union
      ((rawPureFairCoordField_mono subset_union_right) D hD)⟩
  sdiff_mem := by
    rintro A D ⟨J,hJ,hA⟩ ⟨K,hK,hD⟩
    exact ⟨J ∪ K,hJ.union hK,((rawPureFairCoordField_mono subset_union_left) A hA).diff
      ((rawPureFairCoordField_mono subset_union_right) D hD)⟩

theorem rawPureFair_generate_finite_support :
    MeasurableSpace.generateFrom (rawPureFiniteSupportSets Y I)=rawPureProductSigma Y I := by
  rw [←rawPureFairCoordField_univ]
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨J,_,hA⟩
    exact (rawPureFairCoordField_mono (subset_univ J)) A hA
  · apply MeasurableSpace.generateFrom_le
    intro A hA
    rcases hA with hA|⟨i,_,rfl⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨∅,finite_empty,(rawPureFairCoordField_base _) A hA⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨{i},finite_singleton i,rawPureFairCoordField_bit (mem_singleton i)⟩

def rawPureFlipBit (i j : I) (b : Bool) : Bool := by
  classical
  exact if j=i then !b else b

def rawPureCoordinateFlip (i : I) (x : Y × (I→Bool)) : Y × (I→Bool) :=
  (x.1,fun j=>rawPureFlipBit i j (x.2 j))

@[instance_reducible] def RawPureInvariantField {X : Type*} (f : X→X) : MeasurableSpace X where
  MeasurableSet' A := ∀ x,f x∈A ↔ x∈A
  measurableSet_empty := by simp
  measurableSet_compl := fun _ h x=>(h x).not
  measurableSet_iUnion := by
    intro A h x
    simp only [mem_iUnion]
    exact exists_congr (fun n=>h n x)

theorem rawPureFairCoordField_flip_invariant {J : Set I} {i : I} (hi : i∉J) :
    rawPureFairCoordField (Y:=Y) J ≤ RawPureInvariantField (rawPureCoordinateFlip i) := by
  apply MeasurableSpace.generateFrom_le
  intro A hA
  rcases hA with hA|⟨j,hj,rfl⟩
  · obtain ⟨D,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    exact fun _=>Iff.rfl
  · intro x
    have hNe : j≠i := fun h=>hi (h ▸ hj)
    simp [rawPureFairBitEvent,rawPureCoordinateFlip,rawPureFlipBit,hNe]

theorem rawPureFairBit_map_flip (i j : I) : rawPureFairBit.map (rawPureFlipBit i j)=rawPureFairBit := by
  classical
  by_cases h : j=i
  · have hF : rawPureFlipBit i j=Bool.not := by funext b; simp [rawPureFlipBit,h]
    have hN : Measurable Bool.not := Measurable.of_discrete
    rw [hF,rawPureFairBit,Measure.map_add _ _ hN,Measure.map_smul _ hN.aemeasurable,
      Measure.map_smul _ hN.aemeasurable,Measure.map_dirac' hN,Measure.map_dirac' hN]
    exact add_comm _ _
  · have hF : rawPureFlipBit i j=id := by funext b; simp [rawPureFlipBit,h]
    rw [hF,Measure.map_id]

theorem rawPureCoordinateFlip_preserving (β : Measure Y) [IsFiniteMeasure β] (i : I) :
    MeasurePreserving (rawPureCoordinateFlip (Y:=Y) i) (β.prod (rawPureFairCoinLaw I))
      (β.prod (rawPureFairCoinLaw I)) := by
  have hm (j : I) : Measurable (rawPureFlipBit i j) := Measurable.of_discrete
  have hπ : MeasurePreserving (fun x j=>rawPureFlipBit i j (x j))
      (rawPureFairCoinLaw I) (rawPureFairCoinLaw I) := by
    refine ⟨measurable_pi_iff.mpr (fun j=>(hm j).comp (measurable_pi_apply j)),?_⟩
    simp only [rawPureFairCoinLaw,Measure.infinitePi_map_pi _ hm,rawPureFairBit_map_flip]
  exact (MeasurePreserving.id β).prod hπ

#print axioms rawPureFair_countable_support
#print axioms rawPureFair_generate_finite_support
#print axioms rawPureCoordinateFlip_preserving

theorem rawPureFairCoordField_le_univ (J : Set I) :
    rawPureFairCoordField (Y:=Y) J ≤ rawPureProductSigma Y I :=
  (rawPureFairCoordField_mono (subset_univ J)).trans rawPureFairCoordField_univ.le

theorem rawPureFairBit_no_read_on_flip_overlap (β : Measure Y) [IsFiniteMeasure β]
    (A D : Set (Y × (I→Bool))) (i : I)
    (hD : RawMS (RawPureInvariantField (rawPureCoordinateFlip i)) D)
    (h : ∀ᵐ x∂β.prod (rawPureFairCoinLaw I),
      x∈A∩rawPureFairBitEvent i ↔ x∈A∩D) :
    (β.prod (rawPureFairCoinLaw I)) (A ∩ (rawPureCoordinateFlip i) ⁻¹' A) = 0 := by
  let T := rawPureCoordinateFlip (Y:=Y) i
  let ρ := β.prod (rawPureFairCoinLaw I)
  have hp := rawPureCoordinateFlip_preserving β i
  have h' : ∀ᵐ x∂ρ,T x ∈ A∩rawPureFairBitEvent i ↔ T x∈A∩D :=
    hp.quasiMeasurePreserving.ae h
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [h,h'] with x hx hx'
  intro ha
  have h₁ : x∈rawPureFairBitEvent i ↔ x∈D :=
    ⟨fun hbit=>(hx.mp ⟨ha.1,hbit⟩).2,fun hd=>(hx.mpr ⟨ha.1,hd⟩).2⟩
  have h₂ : T x∈rawPureFairBitEvent i ↔ x∈D :=
    ⟨fun hbit=>(hD x).mp (hx'.mp ⟨ha.2,hbit⟩).2,
      fun hd=>(hx'.mpr ⟨ha.2,(hD x).mpr hd⟩).2⟩
  have hf : T x∈rawPureFairBitEvent i ↔ ¬ x∈rawPureFairBitEvent i := by
    cases hbit : x.2 i <;> simp [T,rawPureCoordinateFlip,rawPureFlipBit,rawPureFairBitEvent,hbit]
  tauto

theorem rawPureFair_positive_overlap_some_flip [Infinite I]
    (β : Measure Y) [IsFiniteMeasure β] (A : Set (Y × (I→Bool)))
    (hA : MeasurableSet A) (hpos : (β.prod (rawPureFairCoinLaw I)) A ≠ 0) :
    ∃ i : I,(β.prod (rawPureFairCoinLaw I)) (A ∩ (rawPureCoordinateFlip i) ⁻¹' A)≠0 := by
  classical
  let ρ := β.prod (rawPureFairCoinLaw I)
  have hε : 0 < ρ A/2 := ENNReal.div_pos_iff.mpr ⟨hpos,by norm_num⟩
  have hgen := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ:=ρ)
    (rawPureFiniteSupportSets_ring (Y:=Y) (I:=I))
    (⟨{univ},countable_singleton _,by
        intro X hX
        rw [mem_singleton_iff.mp hX]
        exact ⟨∅,finite_empty,MeasurableSet.univ⟩,
      by simp⟩ : ∃ D : Set (Set (Y × (I→Bool))), D.Countable ∧
        D ⊆ rawPureFiniteSupportSets Y I ∧ ρ (⋃₀ D)ᶜ=0)
    rawPureFair_generate_finite_support.symm hA hε
  obtain ⟨D,⟨J,hJ,hD⟩,hclose⟩ := hgen
  obtain ⟨i,hi⟩ := hJ.exists_notMem
  let T := rawPureCoordinateFlip (Y:=Y) i
  have hDT : ∀ x,T x∈D ↔ x∈D := (rawPureFairCoordField_flip_invariant hi) D hD
  have hp := rawPureCoordinateFlip_preserving β i
  have hmD : MeasurableSet D := rawPureFairCoordField_le_univ J D hD
  have hTS : ρ (T ⁻¹' (D ∆ A))=ρ (D ∆ A) := by
    rw [←Measure.map_apply hp.measurable (hmD.symmDiff hA),hp.map_eq]
  refine ⟨i,fun h0=>?_⟩
  have hSub : A ⊆ ((D ∆ A) ∪ T ⁻¹' (D ∆ A)) ∪ (A ∩ T ⁻¹' A) := by
    intro x hx
    by_cases hD' : x∈D
    · by_cases hT : T x ∈ A
      · exact Or.inr ⟨hx,hT⟩
      · exact Or.inl (Or.inr (Or.inl ⟨(hDT x).mpr hD',hT⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hx,hD'⟩))
  have hle : ρ A≤ρ (D ∆ A)+ρ (D ∆ A) := by
    calc
      ρ A ≤ ρ (((D ∆ A) ∪ T ⁻¹' (D ∆ A)) ∪ (A ∩ T ⁻¹' A)) := measure_mono hSub
      _ ≤ ρ ((D ∆ A) ∪ T ⁻¹' (D ∆ A)) + ρ (A ∩ T ⁻¹' A) := measure_union_le _ _
      _ = ρ ((D ∆ A) ∪ T ⁻¹' (D ∆ A)) := by rw [h0,add_zero]
      _ ≤ ρ (D ∆ A) + ρ (T ⁻¹' (D ∆ A)) := measure_union_le _ _
      _ = ρ (D ∆ A) + ρ (D ∆ A) := congrArg (ρ (D ∆ A)+·) hTS
  have hfinite : ρ A ≠ ∞ := measure_ne_top _ _
  have hfin2 : ρ A / 2 ≠ ∞ := ENNReal.div_ne_top hfinite (by norm_num)
  exact (not_lt_of_ge hle) (calc
    ρ (D ∆ A)+ρ (D ∆ A) < ρ A/2+ρ A/2 := ENNReal.add_lt_add hclose hclose
    _ = ρ A := ENNReal.add_halves _)

theorem rawPureFair_no_zero_read_on_positive [Infinite I]
    (β : Measure Y) [IsFiniteMeasure β] (A : Set (Y × (I→Bool)))
    (hA : MeasurableSet A) (hpos : (β.prod (rawPureFairCoinLaw I)) A≠0) :
    relativeMeasuredType (β.prod (rawPureFairCoinLaw I)) (rawPureFairBaseField Y I) A ≠ 0 := by
  intro h0
  obtain ⟨S,hS,hcard⟩ := (relativeMeasuredType_min
    (β.prod (rawPureFairCoinLaw I)) (rawPureFairBaseField Y I) A).1
  have hS0 : S=∅ := Cardinal.mk_set_eq_zero_iff.mp (hcard.trans h0)
  obtain ⟨i,hi⟩ := rawPureFair_positive_overlap_some_flip β A hA hpos
  have hBit : RawMS (rawPureProductSigma Y I) (rawPureFairBitEvent (Y:=Y) i) :=
    rawPureFairCoordField_le_univ univ _ (rawPureFairCoordField_bit (mem_univ i))
  obtain ⟨D,hD,hread⟩ := hS.2 _ (hA.inter hBit) (inter_subset_left)
  rw [hS0,bankField_empty] at hD
  exact hi (rawPureFairBit_no_read_on_flip_overlap β A D i
    ((rawPureFairCoordField_flip_invariant (notMem_empty i)) _
      ((rawPureFairCoordField_base (∅ : Set I)) D hD)) hread)

theorem rawPureFair_payload_type_of_nonzero_infinite
    (β : Measure Y) [IsFiniteMeasure β] (hβ : β univ≠0) (hI : ℵ₀≤#I) :
    RelativelyHomogeneous (β.prod (rawPureFairCoinLaw I)) (rawPureFairBaseField Y I)
      univ (Cardinal.lift.{u} #I) := by
  classical
  let ρ := β.prod (rawPureFairCoinLaw I)
  let small := rawPureFairBaseField Y I
  let _ : Infinite I := Cardinal.aleph0_le_mk_iff.mp hI
  let c := Cardinal.lift.{u} #I
  have hLow (a : Cardinal.{max u v}) : Cardinal.lift.{v} a = a :=
    Cardinal.lift_id'.{v,u} a
  have hLift (a : Cardinal.{v}) : Cardinal.lift.{max u v} a = Cardinal.lift.{u} a :=
    congrFun Cardinal.lift_umax.{v,u} a
  have hc : ℵ₀≤c := by
    simpa only [c,Cardinal.lift_aleph0] using (Cardinal.lift_le.{u}.mpr hI)
  refine ⟨MeasurableSet.univ,?_,?_⟩
  · change ρ univ≠0
    rw [←univ_prod_univ,show ρ = β.prod (rawPureFairCoinLaw I) from rfl,
      Measure.prod_prod,measure_univ (μ:=rawPureFairCoinLaw I),mul_one]
    exact hβ
  intro A _ hA hPos
  apply le_antisymm
  · let S := range (rawPureFairBitEvent (Y:=Y) (I:=I))
    have hB : BankField small S = rawPureProductSigma Y I := by
      simpa only [rawPureFairCoordField,image_univ] using rawPureFairCoordField_univ (Y:=Y) (I:=I)
    have hgen : RelativeGenerators (large:=rawPureProductSigma Y I) ρ small A S := by
      refine ⟨?_,fun B hB' hBA=>⟨B,hB.symm.le _ hB',Eventually.of_forall fun x=>?_⟩⟩
      · intro B hB'
        exact hB.le _ (MeasurableSpace.measurableSet_generateFrom (Or.inr hB'))
      · exact ⟨fun h=>⟨hBA h,h⟩,fun h=>h.2⟩
    exact ((relativeMeasuredType_min (large:=rawPureProductSigma Y I) ρ small A).2 ⟨S,hgen,rfl⟩).trans (by
      simpa only [S,hLow,hLift] using
        (Cardinal.mk_range_le_lift (f:=rawPureFairBitEvent (Y:=Y) (I:=I))))
  · change c ≤ relativeMeasuredType (large:=rawPureProductSigma Y I) ρ small A
    by_cases hIc : c=ℵ₀
    · rw [hIc]
      by_contra! hfin
      obtain ⟨S,hS,hSc⟩ := (relativeMeasuredType_min (large:=rawPureProductSigma Y I) ρ small A).1
      have hSF : S.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hSc.trans_lt hfin)
      obtain ⟨D,_,hD,hDp,hzero⟩ := finite_relative_generators_have_zero_patch (large:=rawPureProductSigma Y I) ρ small hA hPos hSF hS
      exact rawPureFair_no_zero_read_on_positive β D hD hDp hzero
    · have hIu := lt_of_le_of_ne hc (Ne.symm hIc)
      by_contra! hLt
      obtain ⟨S,hS,hSc⟩ := (relativeMeasuredType_min (large:=rawPureProductSigma Y I) ρ small A).1
      obtain ⟨J₀,hJ₀,hAc⟩ := rawPureFair_countable_support hA
      choose J hJ hd using fun s : S=>rawPureFair_countable_support (hS.1 s.1 s.2)
      let K := J₀ ∪ ⋃ s : S,J s
      have hK : Cardinal.lift.{u} #K < c := by
        have hJcard (s : S) : Cardinal.lift.{u} #(J s)≤ℵ₀ :=
          Cardinal.lift_le_aleph0.mpr (Cardinal.le_aleph0_iff_set_countable.mpr (hJ s))
        have hJc : Cardinal.lift.{u} #(⋃ s : S,J s)≤#S*ℵ₀ := by
          have h := Cardinal.mk_iUnion_le_lift J
          simp only [hLow,hLift] at h
          exact h.trans (mul_le_mul_right (ciSup_le' hJcard) _)
        have h₀ := Cardinal.lift_le.{u}.mpr (Cardinal.mk_union_le J₀ (⋃ s : S,J s))
        rw [Cardinal.lift_add] at h₀
        exact h₀.trans_lt (Cardinal.add_lt_of_lt hc
          ((Cardinal.lift_le_aleph0.mpr (Cardinal.le_aleph0_iff_set_countable.mpr hJ₀)).trans_lt hIu)
          (hJc.trans_lt (Cardinal.mul_lt_of_lt hc (hSc.trans_lt hLt) hIu)))
      obtain ⟨i,hi⟩ : ∃ i : I,i∉K := by
        by_contra! h
        rw [eq_univ_of_forall h,Cardinal.mk_univ] at hK
        exact lt_irrefl _ hK
      have hBit : RawMS (rawPureProductSigma Y I) (rawPureFairBitEvent (Y:=Y) i) :=
        rawPureFairCoordField_le_univ univ _ (rawPureFairCoordField_bit (mem_univ i))
      obtain ⟨D,hD,hread⟩ := hS.2 _ (hA.inter hBit) (inter_subset_left)
      have hDF : RawMS (rawPureFairCoordField (Y:=Y) K) D :=
        (bankField_le (large:=rawPureFairCoordField (Y:=Y) K) small (rawPureFairCoordField_base K) S
          (fun W hW=>(rawPureFairCoordField_mono
            ((subset_iUnion J (⟨W,hW⟩ : S)).trans subset_union_right)) _ (hd ⟨W,hW⟩))) D hD
      have hInv := rawPureFairCoordField_flip_invariant (Y:=Y) hi
      have hAi := hInv A ((rawPureFairCoordField_mono (show J₀⊆K from subset_union_left)) A hAc)
      apply hPos
      have hEq : A∩(rawPureCoordinateFlip i) ⁻¹' A=A :=
        inter_eq_left.mpr (fun x hx=>(hAi x).mpr hx)
      exact hEq ▸ rawPureFairBit_no_read_on_flip_overlap β A D i (hInv D hDF) hread

#print axioms rawPureFair_payload_type_of_nonzero_infinite

theorem rawPureFair_payload_type_of_empty
    (β : Measure Y) [IsFiniteMeasure β] (hβ : β univ≠0) [IsEmpty I] :
    RelativelyHomogeneous (β.prod (rawPureFairCoinLaw I)) (rawPureFairBaseField Y I)
      univ 0 := by
  let ρ := β.prod (rawPureFairCoinLaw I)
  let small := rawPureFairBaseField Y I
  refine ⟨MeasurableSet.univ,?_,?_⟩
  · change ρ univ≠0
    rw [←univ_prod_univ,show ρ = β.prod (rawPureFairCoinLaw I) from rfl,
      Measure.prod_prod,measure_univ (μ:=rawPureFairCoinLaw I),mul_one]
    exact hβ
  intro A _ _ _
  have hB : BankField small (∅ : Set (Set (Y × (I→Bool))))=rawPureProductSigma Y I := by
    have hE : (univ : Set I)=∅ := Set.eq_empty_of_isEmpty _
    simpa only [rawPureFairCoordField,hE,image_empty] using rawPureFairCoordField_univ (Y:=Y) (I:=I)
  have hgen : RelativeGenerators (large:=rawPureProductSigma Y I) ρ small A ∅ :=
    ⟨by simp,fun B hB' hBA=>⟨B,hB.symm.le _ hB',Eventually.of_forall
      fun x=>⟨fun h=>⟨hBA h,h⟩,fun h=>h.2⟩⟩⟩
  refine le_antisymm ((relativeMeasuredType_min (large:=rawPureProductSigma Y I) ρ small A).2 ?_) bot_le
  exact ⟨∅,hgen,Cardinal.mk_eq_zero _⟩

#print axioms rawPureFair_payload_type_of_empty

end
end InvariantsAndUniversality.MeasureGeometry
