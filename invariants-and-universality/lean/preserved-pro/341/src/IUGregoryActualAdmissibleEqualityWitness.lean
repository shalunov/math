import IUGregoryActualAdmissibleNamedAtomicProjection
import IUGregoryActualAdmissibleNegationInference

open Function
universe eqD

namespace InvariantsUniversality.GregoryFragment
open AdmissibleHenkin

/-- An actual context row for equality at two designated name
numerals. The evidence stores the source row and its physical
atom-projection graphs. The equality conclusion reads true binary
zero, never the ordinary label at numerical slot zero. -/
def RawEqualityWitness {D : Type eqD} (R : D→D→Prop)
    (omega zero one two sign ctx evidence x y : D) : Prop :=
  ∃ row pair input value packet,ModelsSetPair R evidence row pair ∧
    ModelsSetPair R pair input value ∧ R row ctx ∧ ModelsSetPair R row sign packet ∧
    RawNamedAtomProjection R omega zero two packet zero two input value ∧
    RawRunValue R value zero x ∧ RawRunValue R value one y

namespace DeltaFormula

def rawEqualityWitnessRowF {n : ℕ}
    (omega zero one two sign row input value x y : Fin n) : DeltaFormula n :=
  bindActualPair row fun up sign' packet=>
    (DeltaFormula.equal sign' (up sign)).and
      ((rawNamedAtomProjectionF (up omega) (up zero) (up two) packet (up zero) (up two)
          (up input) (up value)).and
        ((rawRunValue (up value) (up zero) (up x)).and (rawRunValue (up value) (up one) (up y))))

theorem realize_rawEqualityWitnessRowF {D : Type eqD} (R : D→D→Prop)
    {n : ℕ} (omega zero one two sign row input value x y : Fin n) (v : Fin n→D) :
    (rawEqualityWitnessRowF omega zero one two sign row input value x y).realize R v ↔
      ∃ packet,ModelsSetPair R (v row) (v sign) packet ∧
        RawNamedAtomProjection R (v omega) (v zero) (v two) packet
          (v zero) (v two) (v input) (v value) ∧
        RawRunValue R (v value) (v zero) (v x) ∧ RawRunValue R (v value) (v one) (v y) := by
  unfold rawEqualityWitnessRowF
  have read : (bindActualPair row (fun up sign' packet=>
    (DeltaFormula.equal sign' (up sign)).and
      ((rawNamedAtomProjectionF (up omega) (up zero) (up two) packet (up zero) (up two) (up input) (up value)).and
        ((rawRunValue (up value) (up zero) (up x)).and (rawRunValue (up value) (up one) (up y)))))).realize R v ↔
      ∃ s p,ModelsSetPair R (v row) s p ∧ s=v sign ∧
        RawNamedAtomProjection R (v omega) (v zero) (v two) p (v zero) (v two) (v input) (v value) ∧
        RawRunValue R (v value) (v zero) (v x) ∧ RawRunValue R (v value) (v one) (v y) := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro a s b p
    simp only [DeltaFormula.realize,realize_rawNamedAtomProjectionF,realize_rawRunValue,
      Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨s,p,h,rfl,checked,hx,hy⟩
    exact ⟨p,h,checked,hx,hy⟩
  · rintro ⟨p,h,checked,hx,hy⟩
    exact ⟨v sign,p,h,rfl,checked,hx,hy⟩

def rawEqualityWitnessPayloadF {n : ℕ}
    (omega zero one two sign row pair x y : Fin n) : DeltaFormula n :=
  bindActualPair pair fun up input value=>
    rawEqualityWitnessRowF (up omega) (up zero) (up one) (up two) (up sign) (up row) input value (up x) (up y)

theorem realize_rawEqualityWitnessPayloadF {D : Type eqD} (R : D→D→Prop)
    {n : ℕ} (omega zero one two sign row pair x y : Fin n) (v : Fin n→D) :
    (rawEqualityWitnessPayloadF omega zero one two sign row pair x y).realize R v ↔
      ∃ input value,ModelsSetPair R (v pair) input value ∧
        ∃ packet,ModelsSetPair R (v row) (v sign) packet ∧
          RawNamedAtomProjection R (v omega) (v zero) (v two) packet (v zero) (v two) input value ∧
          RawRunValue R value (v zero) (v x) ∧ RawRunValue R value (v one) (v y) := by
  unfold rawEqualityWitnessPayloadF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro a input b value
  simp only [realize_rawEqualityWitnessRowF,Fin.snoc_castSucc,Fin.snoc_last]

def rawEqualityWitnessF {n : ℕ} (omega zero one two sign ctx evidence x y : Fin n) :
    DeltaFormula n :=
  bindActualPair evidence fun up row pair=>
    (DeltaFormula.mem row (up ctx)).and
      (rawEqualityWitnessPayloadF (up omega) (up zero) (up one) (up two) (up sign) row pair (up x) (up y))

theorem realize_rawEqualityWitnessF {D : Type eqD} (R : D→D→Prop)
    {n : ℕ} (omega zero one two sign ctx evidence x y : Fin n) (v : Fin n→D) :
    (rawEqualityWitnessF omega zero one two sign ctx evidence x y).realize R v ↔
      RawEqualityWitness R (v omega) (v zero) (v one) (v two) (v sign) (v ctx) (v evidence) (v x) (v y) := by
  unfold rawEqualityWitnessF
  have read : (bindActualPair evidence (fun up row pair =>
    (DeltaFormula.mem row (up ctx)).and
      (rawEqualityWitnessPayloadF (up omega) (up zero) (up one) (up two) (up sign) row pair (up x) (up y)))).realize R v ↔
      ∃ row pair,ModelsSetPair R (v evidence) row pair ∧ R row (v ctx) ∧
        ∃ input value,ModelsSetPair R pair input value ∧
          ∃ packet,ModelsSetPair R row (v sign) packet ∧
            RawNamedAtomProjection R (v omega) (v zero) (v two) packet (v zero) (v two) input value ∧
            RawRunValue R value (v zero) (v x) ∧ RawRunValue R value (v one) (v y) := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro a row b pair
    simp only [DeltaFormula.realize,realize_rawEqualityWitnessPayloadF,Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨r,t,ht,hr,input,value,hP,p,hTag,hK,hx,hy⟩
    exact ⟨r,t,input,value,p,ht,hP,hr,hTag,hK,hx,hy⟩
  · rintro ⟨r,t,input,value,p,ht,hP,hr,hTag,hK,hx,hy⟩
    exact ⟨r,t,ht,hr,input,value,hP,p,hTag,hK,hx,hy⟩

end DeltaFormula
namespace RawBank

theorem actual_rawEqualityWitness_exact
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    {D : Type eqD} (I : RelationTape D) (name : ℕ→D) {sign ctx cert x y : ℕ}
    (h : RawEqualityWitness (rawMem E) omega (nums 0) (nums 1) (nums 2) sign ctx cert x y) :
    ∃ a b row packet,x=nums a ∧ y=nums b ∧ rawMem E row ctx ∧ ModelsSetPair (rawMem E) row sign packet ∧
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I name packet ↔ name a=name b) := by
  obtain ⟨row,_,input,value,packet,_,_,hr,hTag,proj,hx,hy⟩ := h
  have hValue : RawNamedAssignmentGraph (rawMem E) (nums 2) omega value := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,out⟩ := proj
    exact out.1
  obtain ⟨t,read⟩ := H.rawNamedAssignmentGraph_exact.mp hValue
  have inj : Injective (fun i : Fin 2=>nums i.val) := fun i j h=>Fin.ext (H.nat_injective h)
  have ex : x=nums (t 0) := (read.runValue_iff inj (0 : Fin 2) x).mp hx
  have ey : y=nums (t 1) := (read.runValue_iff inj (1 : Fin 2) y).mp hy
  exact ⟨t 0,t 1,row,packet,ex,ey,hr,hTag,
    (B.namedAtomProjection_value_exact H wf parser I name proj).trans
      (H.namedAtomKeyValue_at_equality I name t read)⟩

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawEqualityWitnessF
#print axioms InvariantsUniversality.GregoryFragment.RawBank.actual_rawEqualityWitness_exact
