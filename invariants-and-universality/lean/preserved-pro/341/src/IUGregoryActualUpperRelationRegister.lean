import IUGregoryActualUpperTableFrame
import IUGregoryActualNativeBoundedNatPair

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace DeltaFormula

/-- One exact ordinary upper-atom register check. The genuine
source atom is still on the initial tape; all result fields are
physical raw sets. Field 12 is the actual predecessor of its
positive symbol, and field 13 is proved by the actual Nat.pair
certificate, never a free arithmetic answer. -/
def upperOrdinaryRelationRegisterF : DeltaFormula 27 :=
  (rawAtomFrameF 7 1 9 10 11).and
    ((actualNumeralSuccessorF 12 9).and
      ((rawNatPairF 0 10 12 13 14).and
        ((actualNumeralSuccessorF 6 15).and
          ((actualNumeralSuccessorF 15 16).and
            ((rawUpperPathWitnessF false 0 1 2 1 13 17 16 6 20).and
              ((rawUpperPathWitnessF true 0 1 2 11 10 18 16 15 21).and
                ((rawLiteralFiniteAtomF 1 19 5 3 [(1,6),(2,15)]).and
                  ((actualPair 8 3 22).and ((actualPair 22 3 23).and
                    ((actualPair 23 4 24).and ((twoSet 24 17 25).and
                      ((actualPair 25 4 26).and (twoSet 26 18 19)))))))))))))

end DeltaFormula

namespace OmegaStandard

theorem upper_ordinary_relation_register_sound
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary w k l : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ p q,(∀ x,rawMem E x p ↔ rawMem E x q)→p=q)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (v : Fin 27→ℕ) (om : v 0=omega) (z : v 1=nums 0) (o : v 2=nums 1)
    (two : v 3=nums 2) (three : v 4=nums 3) (four : v 5=nums 4) (width : v 6=nums w)
    {args : Fin k→Fin w} (src : TypedRawAtomTape (E:=E) nums (v 7) (nums 0) (nums (l+1)) args)
    (h : DeltaFormula.upperOrdinaryRelationRegisterF.realize (rawMem E) v) :
    ∃ recv : ActualMarkedFormulaRead.{u} (E:=E) nums B (Formula.codeRelationAt k l args),
      recv.root=v 8 := by
  let R := rawMem E
  simp only [DeltaFormula.upperOrdinaryRelationRegisterF,DeltaFormula.realize,
    DeltaFormula.realize_rawAtomFrameF,DeltaFormula.realize_actualNumeralSuccessorF,
    DeltaFormula.realize_rawUpperPathWitnessF,DeltaFormula.realize_rawLiteralFiniteAtomF,
    DeltaFormula.realize_actualPair,DeltaFormula.realize_twoSet] at h
  obtain ⟨raw,hPrev,hArithmetic,hW1,hW2,hNum,hTup,⟨g,hTable,hTableArgs⟩,hOuter,hInner,
    hAnd,hBoth,hRight,hKids⟩ := h
  obtain ⟨input,hSource,hArgs⟩ := src
  rw [z] at raw
  obtain ⟨_,symEq,arityEq,inputEq⟩ := hSource.fields_unique raw
  obtain ⟨k',l',hk',hl',hlen⟩ :=
    H.actual_natPair_bounded_read_sound ext 0 10 12 13 14 v om hArithmetic
  have hk : v 10=nums k := arityEq.symm
  have eqK : k'=k := H.nat_injective (hk'.symm.trans hk)
  subst k'
  have sym : v 9=nums (l'+1) := by
    apply ext
    intro x
    rw [hl'] at hPrev
    exact (hPrev x).trans (H.2.1 l' x).symm
  have eqL : l'=l := Nat.succ.inj (H.nat_injective (sym.symm.trans symEq.symm))
  subst l'
  have w1 : v 15=nums (w+1) := by
    apply ext
    intro x
    rw [width] at hW1
    exact (hW1 x).trans (H.2.1 w x).symm
  have w2 : v 16=nums (w+1+1) := by
    apply ext
    intro x
    rw [w1] at hW2
    exact (hW2 x).trans (H.2.1 (w+1) x).symm
  let tableArgs : Fin 2→Fin (w+1+1) := ![(Fin.last w).castSucc,Fin.last (w+1)]
  have tableRead : TypedRawAtomTape (E:=E) nums (v 19) (nums 0) (nums 4) tableArgs := by
    refine ⟨g,by simpa only [z,four,two] using hTable,rawLiteralFiniteGraph_iff_index_graph.mp ?_⟩
    show RawLiteralFiniteGraph R (List.ofFn (fun i : Fin 2=>(nums i,nums (tableArgs i)))) g
    change RawLiteralFiniteGraph (rawMem E) [(nums 0,nums w),(nums 1,nums (w+1))] g
    simpa only [z,o,width,w1,List.map_cons,List.map_nil] using hTableArgs
  have shape : RawUpperTableFrame R (nums 2) (nums 3) (v 8) (v 17) (v 18) (v 19) :=
    ⟨v 22,v 23,v 24,v 25,v 26,by simpa only [two] using hOuter,by simpa only [two] using hInner,
      by simpa only [three] using hAnd,hBoth,by simpa only [three] using hRight,hKids⟩
  exact H.actual_upper_relation_frame_exact ext parser tags hn hb hnb args hArgs
    (by simpa only [om,z,o,hlen,w2,width] using hNum)
    (by simpa only [om,z,o,inputEq.symm,hk,w2,w1] using hTup) tableRead shape

theorem upper_ordinary_relation_register_exists
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega w k l src : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ p q,(∀ x,rawMem E x p ↔ rawMem E x q)→p=q)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    {args : Fin k→Fin w} (stamp : TypedRawAtomTape (E:=E) nums src (nums 0) (nums (l+1)) args) :
    ∃ v : Fin 27→ℕ,
      v 0=omega ∧ v 1=nums 0 ∧ v 2=nums 1 ∧ v 3=nums 2 ∧ v 4=nums 3 ∧ v 5=nums 4 ∧
      v 6=nums w ∧ v 7=src ∧ DeltaFormula.upperOrdinaryRelationRegisterF.realize (rawMem E) v := by
  let R := rawMem E
  obtain ⟨input,hInput,hArgs⟩ := stamp
  obtain ⟨root,number,tup,table,nc,tc,hNum,hTup,hTable,hShape⟩ :=
    H.actual_upper_relation_frame_exists (l:=l) ext pair ins args hArgs
  obtain ⟨once,body,both,right,kids,hOuter,hInner,hAnd,hBoth,hRight,hKids⟩ := hShape
  obtain ⟨cert,hArithmetic⟩ := H.actual_natPair_bounded_read_exists ext pair ins k l
  let v : Fin 27→ℕ := ![omega,nums 0,nums 1,nums 2,nums 3,nums 4,nums w,src,root,nums (l+1),
    nums k,input,nums l,nums (Nat.pair k l),cert,nums (w+1),nums (w+1+1),
    number,tup,table,nc,tc,once,body,both,right,kids]
  refine ⟨v,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  have arithmetic : (DeltaFormula.rawNatPairF 0 10 12 13 14).realize R v :=
    (DeltaFormula.realize_rawNatPairF H ext 0 10 12 13 14 v rfl).mpr
      ((DeltaFormula.realize_rawNatPairF H ext 0 1 2 3 4
        (![omega,nums k,nums l,nums (Nat.pair k l),cert] : Fin 5→ℕ) rfl).mp hArithmetic)
  obtain ⟨g,hT,hTG⟩ := hTable
  have hTable' : RawLiteralFiniteGraph R [(nums 0,nums w),(nums 1,nums (w+1))] g :=
    rawLiteralFiniteGraph_iff_index_graph.mpr hTG
  simp only [DeltaFormula.upperOrdinaryRelationRegisterF,DeltaFormula.realize,
    DeltaFormula.realize_rawAtomFrameF,DeltaFormula.realize_actualNumeralSuccessorF,
    DeltaFormula.realize_rawUpperPathWitnessF,DeltaFormula.realize_rawLiteralFiniteAtomF,
    DeltaFormula.realize_actualPair,DeltaFormula.realize_twoSet]
  exact ⟨hInput,H.2.1 l,arithmetic,H.2.1 w,H.2.1 (w+1),hNum,hTup,⟨g,hT,hTable'⟩,
    hOuter,hInner,hAnd,hBoth,hRight,hKids⟩

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.upper_ordinary_relation_register_sound
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.upper_ordinary_relation_register_exists
