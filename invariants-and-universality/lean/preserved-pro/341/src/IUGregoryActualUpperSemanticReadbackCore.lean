import IUGregoryActualUpperLocalInstruction
import IUGregoryActualBoundedTypedConnectiveTruth

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

theorem OmegaStandard.actual_upper_ordinary_input_positive
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega width root out cert : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ p q,(∀ x,rawMem E x p ↔ rawMem E x q)→p=q)
    (h : (DeltaFormula.actualUpperOrdinaryAtomWitnessF 0 1 2 3 4 5 6 7 8 9).realize
      (rawMem E) (![omega,nums 0,nums 1,nums 2,nums 3,nums 4,width,root,out,cert] : Fin 10→ℕ)) :
    ∃ l arity g,RawAtomFrame (rawMem E) root (nums 0) (nums (l+1)) arity g := by
  let R := rawMem E
  let t : Fin 10→ℕ := ![omega,nums 0,nums 1,nums 2,nums 3,nums 4,width,root,out,cert]
  obtain ⟨graph,values,r,_,_,read⟩ :=
    (DeltaFormula.realize_actualUpperOrdinaryAtomWitnessF H ext 0 1 2 3 4 5 6 7 8 9 t rfl).mp h
  let v : Fin 27→ℕ := Fin.append (![omega,nums 0,nums 1,nums 2,nums 3,nums 4,width,root,out] : Fin 9→ℕ) r
  have checked : DeltaFormula.upperOrdinaryRelationRegisterF.realize R v := read
  simp only [DeltaFormula.upperOrdinaryRelationRegisterF,DeltaFormula.realize,
    DeltaFormula.realize_rawAtomFrameF,DeltaFormula.realize_actualNumeralSuccessorF] at checked
  obtain ⟨frame,pred,paired,_⟩ := checked
  obtain ⟨_,l,_,eq,_⟩ := H.actual_natPair_bounded_read_sound ext 0 10 12 13 14 v rfl paired
  have label : v 9=nums (l+1) := by
    apply ext
    intro x
    rw [eq] at pred
    exact (pred x).trans (H.2.1 l x).symm
  rw [label] at frame
  exact ⟨l,v 10,v 11,frame⟩

theorem typed_depth_one_true_iff_depth_zero
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n p : ℕ}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (depthOne : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 1 p)
    (depthZero : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) (n+1) 0 p)
    {D : Type u} (I : RelationTape D) (t : Fin (n+1)→D) :
    OriginalPhysicalTrue (E:=E) nums n I 1 p t ↔ OriginalPhysicalTrue (E:=E) nums (n+1) I 0 p t := by
  obtain ⟨f,code,_⟩ := depthOne.rawCodes_signed.{u} parser
  exact (depthOne.true_sign_of_same_code parser H tags hn hb hnb code I t).trans
    (depthZero.true_sign_of_same_code parser H tags hn hb hnb code I t).symm

def ActualUpperAtomAgreement {D : Type u} (nums : ℕ→ℕ) (I J : RelationTape D) : Prop :=
  ∀ n k l (args : Fin k→Fin n) (t : Fin n→D),
    (Formula.codeRelationAt k l args).realize (originalAddressTape nums J) t ↔ I k (nums (l+1)) (t ∘ args)

def ActualUpperTypedReadback {D : Type u} (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (B : RawBank)
    (I J : RelationTape D) (key out : ℕ) : Prop :=
  ∀ n root,ModelsSetPair (rawMem E) key root (nums n)→
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 root→
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (root+4)→
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 out ∧
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (out+4) ∧
    ∀ t : Fin n→D,OriginalPhysicalTrue (E:=E) nums n J 0 out t ↔
      OriginalPhysicalTrue (E:=E) nums n I 0 root t

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_upper_ordinary_input_positive
