module
public import PrintedLocalMultiplicity1141
public import SharpRepairFrontierMaps
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal Topology
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.Transport.Transfer (fair)
universe u

theorem countably_generated_relative_bound {X : Type u} [large : MeasurableSpace X]
    [cg : @MeasurableSpace.CountablyGenerated X large] (ν : @Measure X large) (small : MeasurableSpace X) (E : Set X) :
    relativeMeasuredType (large := large) ν small E≤ℵ₀ := by
  obtain ⟨S,hS,hs⟩ := cg.isCountablyGenerated
  have hg : RelativeGenerators (large := large) ν small E S := by
    refine ⟨?_,?_⟩
    · intro A hA
      rw [hs]
      exact MeasurableSpace.measurableSet_generateFrom hA
    · intro A ha hE
      refine ⟨A,?_,Eventually.of_forall fun x=>⟨fun h=>⟨hE h,h⟩,fun h=>h.2⟩⟩
      have le : MeasurableSpace.generateFrom S≤BankField small S :=
        MeasurableSpace.generateFrom_le fun _ h=>MeasurableSpace.measurableSet_generateFrom (Or.inr h)
      exact le _ (hs ▸ ha)
  exact ((relativeMeasuredType_min (large := large) ν small E).2 ⟨S,hg,rfl⟩).trans
    (Cardinal.mk_le_aleph0_iff.2 hS.to_subtype)

abbrev ComparisonStream := ℕ→Bool

def comparisonUnitMark {X : Type*} (_ : X) : Unit := ()

theorem comparison_unit_mark_mass {X : Type*} [MeasurableSpace X] (ν : Measure X) :
    ν.map comparisonUnitMark=ν univ • Measure.dirac () := Measure.map_const ν ()

theorem comparison_unit_base_trivial {X : Type*} {E : Set X}
    (h : @MeasurableSet X (OriginalObservableSpace comparisonUnitMark) E) : E=∅ ∨ E=univ := by
  obtain ⟨A,_,e⟩ := MeasurableSpace.measurableSet_comap.1 h
  by_cases hh : ()∈A
  · right
    rw [← e]
    exact eq_univ_of_forall fun _=>hh
  · left
    rw [← e]
    exact eq_empty_of_forall_notMem fun _=>hh

theorem comparison_stream_zero_type_forces_atom (ν : Measure ComparisonStream)
    {E : Set ComparisonStream} (mE : MeasurableSet E) (hp : ν E≠0)
    (h : relativeMeasuredType ν (OriginalObservableSpace comparisonUnitMark) E=0) :
    ∃ z : ComparisonStream,ν {z}≠0 := by
  classical
  obtain ⟨S,hS,hs⟩ := (relativeMeasuredType_min ν (OriginalObservableSpace comparisonUnitMark) E).1
  rw [h] at hs
  let _ : IsEmpty S := Cardinal.mk_eq_zero_iff.1 hs
  have hempty : S=∅ := eq_empty_of_forall_notMem fun A hA=>isEmptyElim (⟨A,hA⟩ : S)
  rw [hempty] at hS
  let A (n : ℕ) := {w : ComparisonStream | w n=true}
  have mA (n : ℕ) : MeasurableSet (A n) :=
    show MeasurableSet ((fun s : ComparisonStream=>s n)⁻¹' {true}) from
      (measurable_pi_apply n) (measurableSet_singleton true)
  have dich (n : ℕ) : ν (E∩A n)=0 ∨ ν (E∩(A n)ᶜ)=0 := by
    obtain ⟨B,mb,e⟩ := hS.2 (E∩A n) (mE.inter (mA n)) inter_subset_left
    rw [bankField_empty] at mb
    rcases comparison_unit_base_trivial mb with rfl|rfl
    · left
      have en : E∩A n=ᵐ[ν] (∅ : Set ComparisonStream) :=
        e.mono fun _ hx=>propext (by simpa only [inter_empty] using hx)
      exact (measure_congr en).trans measure_empty
    · right
      have en : E∩(A n)ᶜ=ᵐ[ν] (∅ : Set ComparisonStream) := by
        filter_upwards [e] with x hx
        apply propext
        simp only [mem_inter_iff,mem_univ,and_true] at hx
        simp only [mem_inter_iff,mem_compl_iff,mem_empty_iff_false]
        tauto
      exact (measure_congr en).trans measure_empty
  let w (n : ℕ) : Bool := if ν (E∩A n)=0 then false else true
  have hn (n : ℕ) : ν (E∩{x | x n≠w n})=0 := by
    by_cases he : ν (E∩A n)=0
    · have ee : {x : ComparisonStream | x n≠w n}=A n := by ext x; simp [w,he,A]
      rw [ee]; exact he
    · have ee : {x : ComparisonStream | x n≠w n}=(A n)ᶜ := by ext x; simp [w,he,A]
      rw [ee]; exact (dich n).resolve_left he
  have hz : ν (E\{w})=0 := by
    apply measure_mono_null (t:=⋃ n,E∩{x | x n≠w n}) _ (measure_iUnion_null hn)
    intro x hx
    have ne : x≠w := hx.2
    have hne : ∃ n,x n≠w n := by
      by_contra! he
      exact ne (funext he)
    obtain ⟨n,hn⟩ := hne
    exact mem_iUnion.2 ⟨n,hx.1,hn⟩
  refine ⟨w,fun hw=>hp ?_⟩
  apply measure_mono_null (t:=(E\{w})∪{w}) _ (measure_union_null hz hw)
  intro x hx
  by_cases eq : x=w
  · exact Or.inr eq
  · exact Or.inl ⟨hx,eq⟩

theorem comparison_diffuse_homogeneous (a : Measure ComparisonStream) (ha : a≠0)
    (hnull : ∀ x : ComparisonStream,a {x}=0) :
    RelativelyHomogeneous a (OriginalObservableSpace comparisonUnitMark) univ ℵ₀ := by
  refine ⟨MeasurableSet.univ,fun h=>ha (Measure.measure_univ_eq_zero.1 h),?_⟩
  intro E _ mE hE
  apply le_antisymm (countably_generated_relative_bound a _ E)
  by_contra! he
  obtain ⟨S,hS,hs⟩ := (relativeMeasuredType_min a (OriginalObservableSpace comparisonUnitMark) E).1
  have fin : S.Finite := Cardinal.mk_lt_aleph0_iff.1 (hs.symm ▸ he)
  obtain ⟨D,_,mD,hD,eq⟩ := finite_relative_generators_have_zero_patch a
    (OriginalObservableSpace comparisonUnitMark) mE hE fin hS
  obtain ⟨z,hz⟩ := comparison_stream_zero_type_forces_atom a mD hD eq
  exact hz (hnull z)

theorem comparison_dirac_homogeneous (z : ComparisonStream) :
    RelativelyHomogeneous (Measure.dirac z) (OriginalObservableSpace comparisonUnitMark) univ 0 := by
  refine ⟨MeasurableSet.univ,by simp,?_⟩
  intro E _ mE hE
  have hz : z∈E := by by_contra e; exact hE (by rw [Measure.dirac_apply' _ mE]; simp [e])
  apply le_antisymm ?_ bot_le
  apply (relativeMeasuredType_min (Measure.dirac z) (OriginalObservableSpace comparisonUnitMark) E).2
  refine ⟨∅,⟨fun _ h=>False.elim h,?_⟩,Cardinal.mk_eq_zero _⟩
  intro B mB hB
  by_cases h : z∈B
  · refine ⟨univ,?_,?_⟩
    · exact @MeasurableSet.univ _ (BankField (OriginalObservableSpace comparisonUnitMark) ∅)
    · have hh : ∀ᵐ x ∂Measure.dirac z,x∈B := (ae_dirac_iff mB).2 h
      have hh' : ∀ᵐ x ∂Measure.dirac z,x∈E := (ae_dirac_iff mE).2 hz
      filter_upwards [hh,hh'] with x hx hy
      simp [hx,hy]
  · refine ⟨∅,?_,?_⟩
    · exact @MeasurableSet.empty _ (BankField (OriginalObservableSpace comparisonUnitMark) ∅)
    · have hh : ∀ᵐ x ∂Measure.dirac z,x∈Bᶜ := (ae_dirac_iff mB.compl).2 h
      filter_upwards [hh] with x hx
      have h' : x∉B := hx
      simp [h']

#print axioms comparison_diffuse_homogeneous
#print axioms comparison_dirac_homogeneous
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
