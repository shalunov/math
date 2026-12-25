import IUGregoryActualWrongArityCertificate
import IUGregoryActualSemanticReadBank
import IUGregoryActualCanonicalFormulaRepresentatives

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace ActualMarkedFormulaRead

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary : ℕ}
variable (H : OmegaStandard E nums omega)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)

include H parser tags hn hb hnb in
/-- Read the exact printed wrong-arity axiom from a diagonal atom,
its literal negation, and its certified descending universal
trace. The existing output graph row, not a fresh chosen root,
is what is declared Legal. -/
theorem read_given_closed_wrong_arity_trace
    {k l atom input root rows : ℕ}
    (diagonal : RawDiagonalAtom (rawMem E) (nums 0) (nums (l+1)) (nums k) atom)
    (negative : ModelsSetPair (rawMem E) input (nums 1) atom)
    (trace : RawFiniteUniversalTrace (rawMem E) (nums 0) (nums k) (nums (k+1))
      (nums 1) (nums 2) input root rows) :
    ∃ P : ActualMarkedFormulaRead.{u} (E:=E) nums B (finitePairWrongArityAxiom k l),P.root=root := by
  have stamp := H.rawDiagonalAtom_typed diagonal
  have label : RawBank.OriginalNumeralSymbol nums k (nums (l+1)) := Or.inl ⟨l,rfl⟩
  let A : ActualMarkedFormulaRead.{u} (E:=E) nums B (Formula.relation (n:=k) (k:=k) l id) :=
    ⟨atom,.atomNode stamp,RawBank.mark_physical_atom parser stamp label,
      fun D I _ t=>(OriginalPhysicalTrue.atom_exact (base:=k) (d:=0) H tags hn hb hnb stamp I t).trans Iff.rfl⟩
  obtain ⟨N,hN⟩ := read_given_negation H parser tags hn hb hnb A negative
  have run : RawFiniteUniversalTrace (rawMem E) (nums 0) (nums k) (nums (k+1))
      (nums 1) (nums 2) N.root root rows := hN.symm ▸ trace
  exact ActualMarkedFormulaRead.read_finite_universal_trace H parser tags hn hb hnb N run

include H parser tags hn hb hnb in
/-- Soundness of a *genuine physical* closed wrong-arity packet.
No abstract syntax predicate or outer covering collection is
accepted in the packet itself. -/
theorem read_closed_wrong_arity_packet
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    {root witness rows : ℕ}
    (packet : RawClosedWrongArityCertificate (rawMem E) nums omega root witness rows) :
    ∃ k l,finitePairWrongArity k l ∧
      ∃ P : ActualMarkedFormulaRead.{u} (E:=E) nums B (finitePairWrongArityAxiom k l),P.root=root := by
  obtain ⟨top,input,_,hTop,bound,_,hSucc,trace,l,hl,hAr,atom,hNeg,hAtom⟩ := packet
  obtain ⟨k,rfl⟩ := (H.2.2 top).mp hTop
  have be : bound=nums (k+1) := ext _ _ (fun x=>(hSucc x).trans (H.2.1 k x).symm)
  subst bound
  refine ⟨k,l,⟨hl,fun e=>hAr (congrArg nums e)⟩,?_⟩
  exact read_given_closed_wrong_arity_trace H parser tags hn hb hnb hAtom hNeg trace

include H parser tags hn hb hnb in
/-- For any displayed wrong-arity instance, build the *bounded*
physical witness and an exact read of that very printed instance. -/
theorem actual_closed_wrong_arity_packet_exists
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (k l : ℕ) (wrong : finitePairWrongArity k l) :
    ∃ root witness rows,DeltaFormula.closedWrongArityTheoryF.realize (rawMem E)
        ![omega,nums 0,root,witness,rows] ∧
      ∃ P : ActualMarkedFormulaRead.{u} (E:=E) nums B (finitePairWrongArityAxiom k l),P.root=root := by
  obtain ⟨atom,stamp⟩ :=
    H.actual_numeral_argument_atom_tape pair ins (atom:=nums 0) (sym:=nums (l+1)) (id : Fin k→Fin k)
  have diag := H.typed_id_atom_rawDiagonal stamp
  obtain ⟨input,hN⟩ := pair (nums 1) atom
  obtain ⟨root,rows,trace⟩ := H.actual_finite_universal_trace ext pair ins k (nums 1) (nums 2) input
  obtain ⟨witness,hW⟩ := pair (nums k) input
  have inOmega (n : ℕ) : rawMem E (nums n) omega := (H.2.2 _).mpr ⟨n,rfl⟩
  have mismatch : nums k≠nums (finitePairArity l) := fun e=>wrong.2 (H.nat_injective e)
  have packet : RawClosedWrongArityCertificate (rawMem E) nums omega root witness rows :=
    ⟨nums k,input,hW,inOmega k,nums (k+1),inOmega (k+1),H.2.1 k,trace,l,wrong.1,mismatch,atom,hN,diag⟩
  refine ⟨root,witness,rows,(DeltaFormula.realize_closedWrongArityTheoryF H ext
    (nums 0) root witness rows).mpr ⟨rfl,packet⟩,?_⟩
  exact read_given_closed_wrong_arity_trace H parser tags hn hb hnb diag hN trace

end ActualMarkedFormulaRead

/-- The entire countable wrong-arity seed is one actual Legal
theory at width zero. One fixed five-slot bounded syntax checker
covers every finite input arity. The old finite clause arities
are the printed ones and no finite upper arity bound is imposed. -/
theorem OmegaStandard.actual_finitePairArityTheory_is_legal
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary : ℕ}
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (H : OmegaStandard E nums omega)
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B 0 finitePairArityTheory) := by
  classical
  refine ⟨⟨omega,DeltaFormula.closedWrongArityTheoryF,?_,?_,?_⟩⟩
  · intro n p y z h
    exact H.nat_injective ((DeltaFormula.realize_closedWrongArityTheoryF H ext _ p y z).mp h).1
  · intro p y z h
    have cert := ((DeltaFormula.realize_closedWrongArityTheoryF H ext _ p y z).mp h).2
    obtain ⟨k,l,_,read,rfl⟩ :=
      ActualMarkedFormulaRead.read_closed_wrong_arity_packet.{u} H parser tags hn hb hnb ext cert
    exact ⟨read.typed,read.marked⟩
  · intro D I eq t
    constructor
    · intro all p y z h
      have cert := ((DeltaFormula.realize_closedWrongArityTheoryF H ext _ p y z).mp h).2
      obtain ⟨k,l,hWrong,read,rfl⟩ :=
        ActualMarkedFormulaRead.read_closed_wrong_arity_packet.{u} H parser tags hn hb hnb ext cert
      exact (read.truth D I eq t).mpr (all _ ⟨k,l,hWrong,rfl⟩)
    · intro all f hf
      obtain ⟨k,l,hWrong,rfl⟩ := hf
      obtain ⟨p,y,z,check,read,rfl⟩ :=
        ActualMarkedFormulaRead.actual_closed_wrong_arity_packet_exists.{u}
          H parser tags hn hb hnb ext pair ins k l hWrong
      exact (read.truth D I eq t).mp (all _ y z check)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_finitePairArityTheory_is_legal
