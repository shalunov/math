import IUGregoryActualAdmissibleEqualityWitness

open Function
universe eqD

namespace InvariantsUniversality.GregoryFragment
open AdmissibleHenkin

def RawEqualityEdgeBank {D : Type eqD} (R : D→D→Prop)
    (omega zero one two yes ctx bank x y : D) : Prop :=
  ∃ cert,R cert bank ∧
    (RawEqualityWitness R omega zero one two yes ctx cert x y ∨
      RawEqualityWitness R omega zero one two yes ctx cert y x)

/-- Reflexivity, symmetry, and transitivity are the zero-edge,
reversed one-edge, and two-edge instances of one finite name path.
The edges read actual positive equality rows of the kept context. -/
def RawNamedEqualityPath {D : Type eqD} (R : D→D→Prop)
    (omega zero one two yes ctx len width roster bank x y : D) : Prop :=
  R len omega ∧ (∀ z,R z width↔R z len∨z=len) ∧
    RawNamedAssignmentGraph R width omega roster ∧
    RawRunValue R roster zero x ∧ RawRunValue R roster len y ∧
    ∀ i,R i len→∃ j,R j width ∧ (∀ z,R z j↔R z i∨z=i) ∧
      ∃ a b,R a omega ∧ R b omega ∧ RawRunValue R roster i a ∧
        RawRunValue R roster j b ∧ RawEqualityEdgeBank R omega zero one two yes ctx bank a b

namespace DeltaFormula

def rawEqualityEdgeBankF {n : ℕ}
    (omega zero one two yes ctx bank x y : Fin n) : DeltaFormula n :=
  bExists bank fun up c=>
    (rawEqualityWitnessF (up omega) (up zero) (up one) (up two) (up yes) (up ctx) c (up x) (up y)).bOr
      (rawEqualityWitnessF (up omega) (up zero) (up one) (up two) (up yes) (up ctx) c (up y) (up x))

theorem realize_rawEqualityEdgeBankF {D : Type eqD} (R : D→D→Prop)
    {n : ℕ} (omega zero one two yes ctx bank x y : Fin n) (v : Fin n→D) :
    (rawEqualityEdgeBankF omega zero one two yes ctx bank x y).realize R v ↔
      RawEqualityEdgeBank R (v omega) (v zero) (v one) (v two) (v yes) (v ctx) (v bank) (v x) (v y) := by
  simp only [rawEqualityEdgeBankF,RawEqualityEdgeBank,realize_bExists,realize_bOr,
    realize_rawEqualityWitnessF,Fin.snoc_castSucc,Fin.snoc_last]

def rawEqualityPathAdjacencyF {n : ℕ}
    (omega zero one two yes ctx width roster bank i : Fin n) : DeltaFormula n :=
  bExists width fun up j =>
    (actualNumeralSuccessorF (up i) j).and
      (bExists (up omega) fun lift a =>
        bExists (lift (up omega)) fun move b =>
          (rawRunValue (move (lift (up roster))) (move (lift (up i))) (move a)).and
            ((rawRunValue (move (lift (up roster))) (move (lift j)) b).and
              (rawEqualityEdgeBankF (move (lift (up omega))) (move (lift (up zero)))
                (move (lift (up one))) (move (lift (up two))) (move (lift (up yes)))
                (move (lift (up ctx))) (move (lift (up bank))) (move a) b)))

theorem realize_rawEqualityPathAdjacencyF {D : Type eqD} (R : D→D→Prop)
    {n : ℕ} (omega zero one two yes ctx width roster bank i : Fin n) (v : Fin n→D) :
    (rawEqualityPathAdjacencyF omega zero one two yes ctx width roster bank i).realize R v ↔
      ∃ j,R j (v width) ∧ (∀ z,R z j↔R z (v i)∨z=v i) ∧
        ∃ a b,R a (v omega) ∧ R b (v omega) ∧ RawRunValue R (v roster) (v i) a ∧
          RawRunValue R (v roster) j b ∧
          RawEqualityEdgeBank R (v omega) (v zero) (v one) (v two) (v yes) (v ctx) (v bank) a b := by
  simp only [rawEqualityPathAdjacencyF,realize_bExists,DeltaFormula.realize,
    realize_actualNumeralSuccessorF,realize_rawRunValue,realize_rawEqualityEdgeBankF,
    Fin.snoc_castSucc,Fin.snoc_last]
  constructor
  · rintro ⟨j,hj,s,a,ha,b,hb,hx,hy,h⟩
    exact ⟨j,hj,s,a,b,ha,hb,hx,hy,h⟩
  · rintro ⟨j,hj,s,a,b,ha,hb,hx,hy,h⟩
    exact ⟨j,hj,s,a,ha,b,hb,hx,hy,h⟩

def rawNamedEqualityPathF {n : ℕ}
    (omega zero one two yes ctx len width roster bank x y : Fin n) : DeltaFormula n :=
  (DeltaFormula.mem len omega).and
    ((actualNumeralSuccessorF len width).and
      ((rawNamedAssignmentGraphF width omega roster).and
        ((rawRunValue roster zero x).and ((rawRunValue roster len y).and
          (bAll len fun up i=>rawEqualityPathAdjacencyF (up omega) (up zero) (up one) (up two)
            (up yes) (up ctx) (up width) (up roster) (up bank) i)))))

theorem realize_rawNamedEqualityPathF {D : Type eqD} (R : D→D→Prop)
    {n : ℕ} (omega zero one two yes ctx len width roster bank x y : Fin n) (v : Fin n→D) :
    (rawNamedEqualityPathF omega zero one two yes ctx len width roster bank x y).realize R v ↔
      RawNamedEqualityPath R (v omega) (v zero) (v one) (v two) (v yes) (v ctx)
        (v len) (v width) (v roster) (v bank) (v x) (v y) := by
  simp only [rawNamedEqualityPathF,RawNamedEqualityPath,DeltaFormula.realize,
    realize_actualNumeralSuccessorF,realize_rawNamedAssignmentGraphF,realize_rawRunValue,
    realize_bAll,realize_rawEqualityPathAdjacencyF,Fin.snoc_castSucc,Fin.snoc_last]

end DeltaFormula
namespace RawBank

theorem rawEqualityEdgeBank_holds
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    {D : Type eqD} (I : RelationTape D) (name : ℕ→D) {yes no ctx bank a b : ℕ}
    (hSign : yes≠no)
    (hold : ∀ row,rawMem E row ctx→RawSignedRowHolds (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I name) row)
    (edge : RawEqualityEdgeBank (rawMem E) omega (nums 0) (nums 1) (nums 2) yes ctx bank (nums a) (nums b)) :
    name a=name b := by
  have positive (x y cert : ℕ)
      (h : RawEqualityWitness (rawMem E) omega (nums 0) (nums 1) (nums 2) yes ctx cert (nums x) (nums y)) :
      name x=name y := by
    obtain ⟨u,v,r,p,hx,hy,hr,hP,read⟩ := B.actual_rawEqualityWitness_exact H wf parser I name h
    have ex : x=u := H.nat_injective hx
    have ey : y=v := H.nat_injective hy
    subst u
    subst v
    exact read.mp ((rawSignedRowHolds_yes hSign hP).mp (hold r hr))
  obtain ⟨cert,_,forward|reverse⟩ := edge
  · exact positive a b cert forward
  · exact (positive b a cert reverse).symm

/-- The two outputs are actual names and their values coincide on
every provisional valuation satisfying the entire kept context. -/
theorem rawNamedEqualityPath_holds
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    {D : Type eqD} (I : RelationTape D) (name : ℕ→D) {yes no ctx len width roster bank x y : ℕ}
    (hSign : yes≠no)
    (hold : ∀ row,rawMem E row ctx→RawSignedRowHolds (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I name) row)
    (path : RawNamedEqualityPath (rawMem E) omega (nums 0) (nums 1) (nums 2) yes ctx len width roster bank x y) :
    ∃ a b,x=nums a ∧ y=nums b ∧ name a=name b := by
  obtain ⟨hl,hwidth,graph,hx,hy,edges⟩ := path
  obtain ⟨n,rfl⟩ := (H.2.2 len).mp hl
  have w : width=nums (n+1) := ext _ _ fun z=>(hwidth z).trans (H.2.1 n z).symm
  subst width
  obtain ⟨t,table⟩ := H.rawNamedAssignmentGraph_exact.mp graph
  have inj : Injective (fun i : Fin (n+1)=>nums i.val) := fun i j eq=>Fin.ext (H.nat_injective eq)
  have head : x=nums (t ⟨0,Nat.succ_pos n⟩) := (table.runValue_iff inj ⟨0,Nat.succ_pos n⟩ x).mp hx
  have last : y=nums (t (Fin.last n)) := (table.runValue_iff inj (Fin.last n) y).mp hy
  have next (i : Fin n) : name (t i.castSucc)=name (t ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩) := by
    obtain ⟨j,_,hs,a,b,_,_,ha,hb,he⟩ := edges (nums i.val) (H.member_nat_iff.mpr ⟨i.val,i.isLt,rfl⟩)
    have ej : j=nums (i.val+1) := ext _ _ fun z=>(hs z).trans (H.2.1 i.val z).symm
    subst j
    have ea := (table.runValue_iff inj i.castSucc a).mp ha
    have eb := (table.runValue_iff inj ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ b).mp hb
    rw [ea,eb] at he
    exact B.rawEqualityEdgeBank_holds H wf parser I name hSign hold he
  have along (j : ℕ) (hj : j≤n) :
      name (t ⟨0,Nat.succ_pos n⟩)=name (t ⟨j,Nat.lt_succ_of_le hj⟩) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hlt : j<n := Nat.lt_of_succ_le hj
      exact (ih (Nat.le_of_lt hlt)).trans (next ⟨j,hlt⟩)
  exact ⟨_,_,head,last,along n (Nat.le_refl n)⟩

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawNamedEqualityPathF
#print axioms InvariantsUniversality.GregoryFragment.RawBank.rawNamedEqualityPath_holds
