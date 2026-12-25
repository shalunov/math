import IUGregoryActualAdmissibleNamedTupleComposition
import IUGregoryActualUpperPathReaderComplete

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- The exact physical shape of the printed relation codec's two
binders and ordered semantic conjunctions. The actual sets can
coalesce duplicate child addresses. -/
def RawUpperTableFrame {D : Type u} (R : D→D→Prop)
    (binder all root number tup table : D) : Prop :=
  ∃ one body both right kids,ModelsSetPair R root binder one ∧
    ModelsSetPair R one binder body ∧ ModelsSetPair R body all both ∧
    (∀ c,R c both ↔ c=number ∨ c=right) ∧
    ModelsSetPair R right all kids ∧ (∀ c,R c kids ↔ c=tup ∨ c=table)

theorem actual_upper_table_frame {D : Type u} {R : D→D→Prop}
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b) (binder all number tup table : D) :
    ∃ root,RawUpperTableFrame R binder all root number tup table := by
  obtain ⟨p,hP⟩ := pair tup table
  obtain ⟨_,kids,_,hKids,_⟩ := hP
  obtain ⟨right,hRight⟩ := pair all kids
  obtain ⟨m,hM⟩ := pair number right
  obtain ⟨_,both,_,hBoth,_⟩ := hM
  obtain ⟨body,hBody⟩ := pair all both
  obtain ⟨one,hOne⟩ := pair binder body
  obtain ⟨root,hRoot⟩ := pair binder one
  exact ⟨root,one,body,both,right,kids,hRoot,hOne,hBody,hBoth,hRight,hKids⟩

namespace ActualMarkedFormulaRead

theorem actualUpperTableFrameRead
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n root : ℕ}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    {a b c : Formula (n+1+1)}
    (A : ActualMarkedFormulaRead.{u} (E:=E) nums B a)
    (C : ActualMarkedFormulaRead.{u} (E:=E) nums B b)
    (D : ActualMarkedFormulaRead.{u} (E:=E) nums B c)
    (h : RawUpperTableFrame (rawMem E) (nums 2) (nums 3) root A.root C.root D.root) :
    ∃ U : ActualMarkedFormulaRead.{u} (E:=E) nums B (a.gAnd (b.gAnd c)).existsOne.existsOne,
      U.root=root := by
  obtain ⟨one,body,both,right,kids,hRoot,hOne,hBody,hBoth,hRight,hKids⟩ := h
  let r := ActualMarkedFormulaRead.actualAndAt H parser tags hn hb hnb C D hRight hKids
  let f := ActualMarkedFormulaRead.actualAndAt H parser tags hn hb hnb A r hBody hBoth
  let e := ActualMarkedFormulaRead.actualExistsAt H parser tags hn hb hnb f hOne
  let full := ActualMarkedFormulaRead.actualExistsAt H parser tags hn hb hnb e hRoot
  exact ⟨full,rfl⟩

end ActualMarkedFormulaRead

/-- An ordinary upper atom has one physical program result. Its
certificate uses the actual numeral-pair value, a genuine original
argument graph, the two real path traces and the physical table
atom. This is an arbitrary-carrier, same-assignment read of the
existing exact Formula.codeRelationAt, not a new semantic formula. -/
theorem OmegaStandard.actual_upper_relation_frame_exact
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary w k l input root a b c numberProof tupleProof : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ p q,(∀ x,rawMem E x p ↔ rawMem E x q)→p=q)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (args : Fin k→Fin w)
    (argRead : ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i) (fun i=>nums (args i)) input)
    (numPath : RawUpperPathWitness (rawMem E) false omega (nums 0) (nums 1)
      (nums 0) (nums (Nat.pair k l)) a (nums (w+1+1)) (nums w) numberProof)
    (tuplePath : RawUpperPathWitness (rawMem E) true omega (nums 0) (nums 1)
      input (nums k) b (nums (w+1+1)) (nums (w+1)) tupleProof)
    (table : TypedRawAtomTape (E:=E) nums c (nums 0) (nums 4)
      (![ (Fin.last w).castSucc,Fin.last (w+1)] : Fin 2→Fin (w+1+1)))
    (shape : RawUpperTableFrame (rawMem E) (nums 2) (nums 3) root a b c) :
    ∃ recv : ActualMarkedFormulaRead.{u} (E:=E) nums B (Formula.codeRelationAt k l args),recv.root=root := by
  let R := rawMem E
  let slotA := (Fin.last w).castSucc
  let slotB := Fin.last (w+1)
  let lifted (i : Fin k) := (args i).castSucc.castSucc
  obtain ⟨A,hA⟩ := ActualUpperPathState.of_bounded_witness H ext parser tags hn hb hnb
    (tuple:=false) slotA (fun _=>slotA) (fun bad=>(Bool.false_ne_true bad).elim)
    (fun bad=>(Bool.false_ne_true bad).elim) numPath
  have unique : RawRunFunctional R input := argRead.rawRunFunctional
    (fun i j h=>Fin.ext (H.nat_injective h))
  obtain ⟨C,hC⟩ := ActualUpperPathState.of_bounded_witness H ext parser tags hn hb hnb
    (tuple:=true) slotB lifted (fun _=>unique) (fun _ i=>argRead.1 i) tuplePath
  let T := ActualMarkedFormulaRead.actualOrdinaryAtomAt (n:=w+1+1) (k:=2) (l:=3)
    H parser tags hn hb hnb table
  subst a
  subst b
  exact ActualMarkedFormulaRead.actualUpperTableFrameRead H parser tags hn hb hnb A C T shape

theorem OmegaStandard.actual_upper_relation_frame_exists
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega w k l input : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ p q,(∀ x,rawMem E x p ↔ rawMem E x q)→p=q)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    (args : Fin k→Fin w)
    (argRead : ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i) (fun i=>nums (args i)) input) :
    ∃ root a b c nCert tCert,
      RawUpperPathWitness (rawMem E) false omega (nums 0) (nums 1)
        (nums 0) (nums (Nat.pair k l)) a (nums (w+1+1)) (nums w) nCert ∧
      RawUpperPathWitness (rawMem E) true omega (nums 0) (nums 1)
        input (nums k) b (nums (w+1+1)) (nums (w+1)) tCert ∧
      TypedRawAtomTape (E:=E) nums c (nums 0) (nums 4)
        (![ (Fin.last w).castSucc,Fin.last (w+1)] : Fin 2→Fin (w+1+1)) ∧
      RawUpperTableFrame (rawMem E) (nums 2) (nums 3) root a b c := by
  let slotA := (Fin.last w).castSucc
  let slotB := Fin.last (w+1)
  let lifted (i : Fin k) := (args i).castSucc.castSucc
  obtain ⟨a,nCert,number⟩ := H.actual_upper_path_witness_exists ext pair ins
    (input:=nums 0) (j:=Nat.pair k l) false slotA (fun _=>slotA) (fun bad=>(Bool.false_ne_true bad).elim)
  obtain ⟨b,tCert,tuple⟩ := H.actual_upper_path_witness_exists ext pair ins
    (input:=input) true slotB lifted (fun _ i=>argRead.1 i)
  obtain ⟨c,table⟩ := H.actual_numeral_argument_atom_tape pair ins (atom:=nums 0) (sym:=nums 4)
    (![slotA,slotB] : Fin 2→Fin (w+1+1))
  obtain ⟨root,shape⟩ := actual_upper_table_frame pair (nums 2) (nums 3) a b c
  exact ⟨root,a,b,c,nCert,tCert,number,tuple,table,shape⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_upper_relation_frame_exact
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_upper_relation_frame_exists
