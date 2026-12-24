module
public import PrincipalEventLedger
public import RelativeIntermediateCardinalBound
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal MeasureTheory
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
universe u
variable {X W : Type u} [mX : MeasurableSpace X] [mW : MeasurableSpace W]
variable {α : Measure X} {β : Measure W} (R : PrincipalEventLedger α β) [IsFiniteMeasure β]

@[instance_reducible] def PrincipalEventLedger.intermediate : MeasurableSpace W where
  MeasurableSet' B := @MeasurableSet W mW B ∧
    ∃ A : Set X,@MeasurableSet X mX A ∧ R.out A=β.restrict B
  measurableSet_empty :=
    ⟨MeasurableSet.empty,∅,MeasurableSet.empty,by rw [R.empty,Measure.restrict_empty]⟩
  measurableSet_compl B h := by
    obtain ⟨mB,A,mA,e⟩ := h
    exact ⟨mB.compl,Aᶜ,mA.compl,R.pair_complement mA mB e⟩
  measurableSet_iUnion F h := by
    classical
    choose A mA e using (fun i=>(h i).2)
    let mF (i : ℕ) := (h i).1
    exact ⟨MeasurableSet.iUnion mF,⋃ i,A i,MeasurableSet.iUnion mA,R.union_image A F mA mF e⟩

theorem PrincipalEventLedger.intermediate_le : R.intermediate≤mW :=
  fun _ h=>h.1

theorem PrincipalEventLedger.intermediate_pull {B : Set W} (hB : @MeasurableSet W R.intermediate B) :
    ∃ A : Set X,@MeasurableSet X mX A ∧ R.out A=β.restrict B :=
  hB.2

theorem PrincipalEventLedger.intermediate_push {A : Set X} (hA : @MeasurableSet X mX A) :
    ∃ B : Set W,@MeasurableSet W R.intermediate B ∧ R.out A=β.restrict B := by
  obtain ⟨B,mB,e⟩ := R.carried A hA
  exact ⟨B,⟨mB,A,hA,e⟩,e⟩

local notation "Intermediate" => @PrincipalEventLedger.intermediate X W mX mW α β R _
local notation "MiddleLE" => @PrincipalEventLedger.intermediate_le X W mX mW α β R _
local notation "LedgerOut" => @PrincipalEventLedger.out X W mX mW α β R
local notation "LedgerLaw" => @PrincipalEventLedger.sourceLaw X W mX mW α β R

/-- Pull back relative generators from the actual intermediate event algebra.
No point map, point selection, or underlying standard Borel space is assumed. -/
theorem PrincipalEventLedger.source_relative_type_le
    {baseX : MeasurableSpace X} {baseW : MeasurableSpace W} (hx : baseX≤mX) (hw : baseW≤Intermediate)
    (back : ∀ B : Set W,@MeasurableSet W baseW B→
      ∃ A : Set X,@MeasurableSet X baseX A ∧ LedgerOut A=β.restrict B) :
    relativeMeasuredType (large:=mX) LedgerLaw baseX univ≤
    relativeMeasuredType (large:=Intermediate) (β.trim MiddleLE) baseW univ := by
  classical
  let _ : MeasurableSpace X := mX
  let _ : MeasurableSpace W := mW
  obtain ⟨S,gen,eq⟩ := (relativeMeasuredType_min (large:=Intermediate)
    (β.trim MiddleLE) baseW univ).1
  choose s ms es using (fun j : S=>R.intermediate_pull (gen.1 _ j.2))
  let T : Set (Set X) := range s
  have mT : ∀ A∈T,@MeasurableSet X mX A := by
    rintro _ ⟨j,rfl⟩
    exact ms j
  have leT := bankField_le (large:=mX) baseX hx T mT
  have leS := bankField_le (large:=Intermediate) baseW hw S gen.1
  have lift {B : Set W} (my : @MeasurableSet W (BankField baseW S) B) :
      ∃ A : Set X,@MeasurableSet X (BankField baseX T) A ∧ LedgerOut A=β.restrict B := by
    induction B,my using MeasurableSpace.generateFrom_induction with
    | hC B hB =>
      rcases hB with hb | hb
      · obtain ⟨A,mA,hA⟩ := back B hb
        exact ⟨A,MeasurableSpace.measurableSet_generateFrom (Or.inl mA),hA⟩
      · let j : S := ⟨B,hb⟩
        exact ⟨s j,MeasurableSpace.measurableSet_generateFrom (Or.inr (mem_range_self j)),es j⟩
    | empty =>
      exact ⟨∅,@MeasurableSet.empty X (BankField baseX T),by rw [R.empty,Measure.restrict_empty]⟩
    | compl B mB ih =>
      obtain ⟨A,mA,hA⟩ := ih
      exact ⟨Aᶜ,mA.compl,R.pair_complement (leT _ mA) (MiddleLE _ (leS _ mB)) hA⟩
    | iUnion B mB ih =>
      choose A mA e using ih
      exact ⟨⋃ n,A n,MeasurableSet.iUnion mA,R.union_image A B (fun n=>leT _ (mA n))
        (fun n=>MiddleLE _ (leS _ (mB n))) e⟩
  have genT : RelativeGenerators (large:=mX) LedgerLaw baseX univ T := by
    refine ⟨mT,fun A mA _=>?_⟩
    obtain ⟨B,mB,hB⟩ := R.intermediate_push mA
    obtain ⟨V,mV,e⟩ := gen.2 B mB (subset_univ _)
    obtain ⟨C,mC,hC⟩ := lift mV
    have be : B=ᵐ[β.trim MiddleLE] V := by
      filter_upwards [e] with x hx
      exact propext (by simpa only [univ_inter] using hx)
    have b'e : B=ᵐ[β] V := ae_of_ae_trim MiddleLE be
    have ex : A=ᵐ[LedgerLaw] C :=
      (R.event_agreement mA (leT _ mC) (MiddleLE _ mB) (MiddleLE _ (leS _ mV)) hB hC).2 b'e
    refine ⟨C,mC,?_⟩
    filter_upwards [ex] with x hx
    simpa only [univ_inter] using iff_of_eq hx
  apply ((relativeMeasuredType_min (large:=mX) LedgerLaw baseX univ).2 ⟨T,genT,rfl⟩).trans
  exact (Cardinal.mk_range_le (f:=s)).trans_eq eq

theorem PrincipalEventLedger.source_relative_type_bound
    {baseX : MeasurableSpace X} {baseW : MeasurableSpace W} (hx : baseX≤mX) (hw : baseW≤Intermediate)
    (back : ∀ B : Set W,@MeasurableSet W baseW B→
      ∃ A : Set X,@MeasurableSet X baseX A ∧ LedgerOut A=β.restrict B)
    (κ : Cardinal.{u}) (hκ : κ=0 ∨ ℵ₀≤κ)
    (ht : relativeMeasuredType (large:=mW) β baseW univ≤κ) :
    relativeMeasuredType (large:=mX) LedgerLaw baseX univ≤κ :=
  (@PrincipalEventLedger.source_relative_type_le X W mX mW α β R _ baseX baseW hx hw back).trans
    (@relative_measured_type_intermediate_le W mW β _ baseW Intermediate hw MiddleLE κ hκ ht)

#print axioms PrincipalEventLedger.source_relative_type_bound
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
