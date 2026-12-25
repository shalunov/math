import IUGregoryActualAdmissibleEqualityPathRule

open Function
universe atomD

namespace InvariantsUniversality.GregoryFragment
open AdmissibleHenkin

def RawSignedAtomicAt {D : Type atomD} (R : D→D→Prop)
    (omega zero two ctx sign row label arity input value : D) : Prop :=
  R row ctx ∧ ∃ p,ModelsSetPair R row sign p ∧
    RawNamedAtomProjection R omega zero two p label arity input value

/-- The two actual value graphs have the same arity. Each pair of
corresponding names is either identical or supported by a positive
equality witness in the same context. The evidence bank is actual,
and the quantifier ranges over the physical arity object. -/
def RawAtomicArgumentsAgree {D : Type atomD} (R : D→D→Prop)
    (omega zero one two yes ctx arity first second bank : D) : Prop :=
  ∀ i,R i arity → ∃ x y,R x omega ∧ R y omega ∧ RawRunValue R first i x ∧
    RawRunValue R second i y ∧ (x=y ∨ RawEqualityEdgeBank R omega zero one two yes ctx bank x y)

namespace DeltaFormula

def rawSignedAtomicAtF {n : ℕ}
    (omega zero two ctx sign row label arity input value : Fin n) : DeltaFormula n :=
  (DeltaFormula.mem row ctx).and
    (bindActualPair row fun up mark p=>
      (DeltaFormula.equal mark (up sign)).and
        (rawNamedAtomProjectionF (up omega) (up zero) (up two) p
          (up label) (up arity) (up input) (up value)))

theorem realize_rawSignedAtomicAtF {D : Type atomD} (R : D→D→Prop) {n : ℕ}
    (om z two ctx sign row label arity input value : Fin n) (v : Fin n→D) :
    (rawSignedAtomicAtF om z two ctx sign row label arity input value).realize R v ↔
      RawSignedAtomicAt R (v om) (v z) (v two) (v ctx) (v sign) (v row) (v label) (v arity) (v input) (v value) := by
  have read : (bindActualPair row (fun up mark p=>
      (DeltaFormula.equal mark (up sign)).and
        (rawNamedAtomProjectionF (up om) (up z) (up two) p
          (up label) (up arity) (up input) (up value)))).realize R v ↔
      ∃ mark p,ModelsSetPair R (v row) mark p ∧ mark=v sign ∧
        RawNamedAtomProjection R (v om) (v z) (v two) p (v label) (v arity) (v input) (v value) := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro a mark b p
    simp only [DeltaFormula.realize,realize_rawNamedAtomProjectionF,Fin.snoc_castSucc,Fin.snoc_last]
  simp only [rawSignedAtomicAtF,RawSignedAtomicAt,DeltaFormula.realize,read]
  constructor
  · rintro ⟨h,mark,p,hp,rfl,hProj⟩
    exact ⟨h,p,hp,hProj⟩
  · rintro ⟨hr,p,hp,hProj⟩
    exact ⟨hr,v sign,p,hp,rfl,hProj⟩

def rawAtomicArgumentsAgreeF {n : ℕ}
    (omega zero one two yes ctx arity first second bank : Fin n) : DeltaFormula n :=
  bAll arity fun up i => bExists (up omega) fun lift x => bExists (lift (up omega)) fun move y=>
    (rawRunValue (move (lift (up first))) (move (lift i)) (move x)).and
      ((rawRunValue (move (lift (up second))) (move (lift i)) y).and
        ((DeltaFormula.equal (move x) y).bOr
          (rawEqualityEdgeBankF (move (lift (up omega))) (move (lift (up zero))) (move (lift (up one)))
            (move (lift (up two))) (move (lift (up yes))) (move (lift (up ctx)))
            (move (lift (up bank))) (move x) y)))

theorem realize_rawAtomicArgumentsAgreeF {D : Type atomD} (R : D→D→Prop) {n : ℕ}
    (om z one two yes ctx arity first second bank : Fin n) (v : Fin n→D) :
    (rawAtomicArgumentsAgreeF om z one two yes ctx arity first second bank).realize R v ↔
      RawAtomicArgumentsAgree R (v om) (v z) (v one) (v two) (v yes) (v ctx) (v arity)
        (v first) (v second) (v bank) := by
  simp only [rawAtomicArgumentsAgreeF,RawAtomicArgumentsAgree,realize_bAll,realize_bExists,
    DeltaFormula.realize,realize_bOr,realize_rawRunValue,realize_rawEqualityEdgeBankF,
    Fin.snoc_castSucc,Fin.snoc_last]
  constructor
  · intro h i hi
    obtain ⟨x,hx,y,hy,e1,e2,agree⟩ := h i hi
    exact ⟨x,y,hx,hy,e1,e2,agree⟩
  · intro h i hi
    obtain ⟨x,y,hx,hy,e1,e2,agree⟩ := h i hi
    exact ⟨x,hx,y,hy,e1,e2,agree⟩

end DeltaFormula
namespace RawBank

theorem rawAtomicArgumentsAgree_values
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    {D : Type atomD} (I : RelationTape D) (name : ℕ→D)
    {yes no ctx k first second bank : ℕ} (hSign : yes≠no)
    (hold : ∀ row,rawMem E row ctx→RawSignedRowHolds (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I name) row)
    {t s : Fin k→ℕ}
    (g1 : ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i.val) (fun i=>nums (t i)) first)
    (g2 : ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i.val) (fun i=>nums (s i)) second)
    (agree : RawAtomicArgumentsAgree (rawMem E) omega (nums 0) (nums 1) (nums 2) yes ctx
      (nums k) first second bank) :
    name ∘ t=name ∘ s := by
  funext i
  obtain ⟨x,y,_,_,hx,hy,eq⟩ := agree (nums i.val) (H.member_nat_iff.mpr ⟨i.val,i.isLt,rfl⟩)
  have inj : Injective (fun j : Fin k=>nums j.val) := fun a b h=>Fin.ext (H.nat_injective h)
  have ex := (g1.runValue_iff inj i x).mp hx
  have ey := (g2.runValue_iff inj i y).mp hy
  rw [ex,ey] at eq
  rcases eq with equal|edge
  · exact congrArg name (H.nat_injective equal)
  · exact B.rawEqualityEdgeBank_holds H wf parser I name hSign hold edge

/-- Ordinary relation congruence never uses a changed arity or label.
It also works for the nullary relation case: the two finite argument
maps are then both empty. -/
theorem rawOrdinaryAtomicCongruenceClash
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    {D : Type atomD} (I : RelationTape D) (name : ℕ→D)
    {yes no ctx k l row row' input input' v v' bank : ℕ} (hSign : yes≠no)
    (pos : RawSignedAtomicAt (rawMem E) omega (nums 0) (nums 2) ctx yes row
      (nums (l+1)) (nums k) input v)
    (neg : RawSignedAtomicAt (rawMem E) omega (nums 0) (nums 2) ctx no row'
      (nums (l+1)) (nums k) input' v')
    (agree : RawAtomicArgumentsAgree (rawMem E) omega (nums 0) (nums 1) (nums 2) yes ctx
      (nums k) v v' bank) :
    RawSignedContextCloses (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I name) ctx := by
  intro hold
  obtain ⟨hr,p,hp,projection1⟩ := pos
  obtain ⟨hr',q,hq,projection2⟩ := neg
  have out1 : RawNamedAssignmentGraph (rawMem E) (nums k) omega v := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,merged⟩ := projection1
    exact merged.1
  have out2 : RawNamedAssignmentGraph (rawMem E) (nums k) omega v' := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,merged⟩ := projection2
    exact merged.1
  obtain ⟨t,g1⟩ := H.rawNamedAssignmentGraph_exact.mp out1
  obtain ⟨s,g2⟩ := H.rawNamedAssignmentGraph_exact.mp out2
  have eq := B.rawAtomicArgumentsAgree_values H wf parser I name hSign hold g1 g2 agree
  have pTrue := (H.namedAtomKeyValue_at_ordinary I name t g1).mp
    ((B.namedAtomProjection_value_exact H wf parser I name projection1).mp
      ((rawSignedRowHolds_yes hSign hp).mp (hold row hr)))
  have qFalse := (rawSignedRowHolds_no hSign hq).mp (hold row' hr')
  exact qFalse ((B.namedAtomProjection_value_exact H wf parser I name projection2).mpr
    ((H.namedAtomKeyValue_at_ordinary I name s g2).mpr (eq ▸ pTrue)))

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawAtomicArgumentsAgreeF
#print axioms InvariantsUniversality.GregoryFragment.RawBank.rawOrdinaryAtomicCongruenceClash
