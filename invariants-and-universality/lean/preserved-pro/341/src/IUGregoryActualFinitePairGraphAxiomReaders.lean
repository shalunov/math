import IUGregoryActualBoundedTypedConnectiveTruth
import IUGregoryActualOriginalRelationLiteralLegal
import IUGregoryFiniteExpansionPairTheory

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
variable (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
variable (ins : HasInternalInsert (rawMem E))

include H parser tags hn hb hnb pair ins in
theorem actual_relation_read {n k : ℕ} (l : ℕ) (args : Fin k→Fin n) :
    Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B (Formula.relation l args)) := by
  obtain ⟨p,stamp⟩ := H.actual_numeral_argument_atom_tape pair ins
    (atom:=nums 0) (sym:=nums (l+1)) args
  exact actual_marked_atom_optional_negation H parser tags hn hb hnb pair stamp
    (Or.inl ⟨l,rfl⟩) (Formula.relation l args) (fun _ _ _ _=>Iff.rfl) false

include H parser tags hn hb hnb pair ins in
theorem actual_equality_read {n : ℕ} (a b : Fin n) :
    Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B (Formula.equal a b)) := by
  obtain ⟨p,stamp⟩ := H.actual_numeral_argument_atom_tape pair ins
    (atom:=nums 0) (sym:=nums 0) (![a,b] : Fin 2→Fin n)
  exact actual_marked_atom_optional_negation H parser tags hn hb hnb pair stamp
    (Or.inr ⟨rfl,rfl⟩) (Formula.equal a b) (fun _ _ eq t=>(eq _).trans Iff.rfl) false

include H parser tags hn hb hnb pair ins in
/-- One actual conjunction of exactly two supplied raw witnesses.
If the two witnesses have the same physical address, their exact
same-assignment reads give both sides, without any duplicate-row
or injective-roster assumption. -/
theorem wrapActualAnd {n : ℕ} {p q : Formula n}
    (P : ActualMarkedFormulaRead.{u} (E:=E) nums B p)
    (Q : ActualMarkedFormulaRead.{u} (E:=E) nums B q) :
    Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B (p.gAnd q)) := by
  let R := rawMem E
  have empty (a : ℕ) : ¬R a (nums 0) := fun ha=>Bool.false_ne_true ((H.1 a).symm.trans ha)
  obtain ⟨single,hSingle⟩ := ins P.root (nums 0)
  obtain ⟨c,hC⟩ := ins Q.root single
  have members (a : ℕ) : R a c ↔ a=Q.root ∨ a=P.root := by
    change rawMem E a c ↔ _
    rw [hC a,hSingle a]
    exact or_congr Iff.rfl ⟨fun d => d.resolve_right (empty a), Or.inl⟩
  obtain ⟨root,hRoot⟩ := pair (nums 3) c
  have typed (a : ℕ) (ha : R a c) :
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 a := by
    rcases (members a).mp ha with e|e
    · exact e.symm ▸ Q.typed
    · exact e.symm ▸ P.typed
  have marked (a : ℕ) (ha : R a c) :
      B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (a+4) := by
    rcases (members a).mp ha with e|e
    · exact e.symm ▸ Q.marked
    · exact e.symm ▸ P.marked
  refine ⟨⟨root,.allNode hRoot typed,RawBank.mark_actual_conjunction_root parser hRoot marked,?_⟩⟩
  intro D I eq t
  rw [Formula.realize_gAnd]
  refine (OriginalPhysicalTrue.conjunction_exact H parser tags hn hb hnb hRoot typed I t).trans ?_
  constructor
  · intro yes
    exact ⟨(P.truth D I eq t).mp (yes P.root ((members _).mpr (Or.inr rfl))),
      (Q.truth D I eq t).mp (yes Q.root ((members _).mpr (Or.inl rfl)))⟩
  · rintro ⟨hp,hq⟩ a ha
    rcases (members a).mp ha with e|e
    · exact e.symm ▸ (Q.truth D I eq t).mpr hq
    · exact e.symm ▸ (P.truth D I eq t).mpr hp

include H parser tags hn hb hnb pair ins in
theorem wrapActualImp {n : ℕ} {p q : Formula n}
    (P : ActualMarkedFormulaRead.{u} (E:=E) nums B p)
    (Q : ActualMarkedFormulaRead.{u} (E:=E) nums B q) :
    Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B (p.gImp q)) := by
  obtain ⟨notQ⟩ := wrapActualNeg H parser tags hn hb hnb pair Q
  obtain ⟨andRead⟩ := wrapActualAnd H parser tags hn hb hnb pair ins P notQ
  exact wrapActualNeg H parser tags hn hb hnb pair andRead

include H parser tags hn hb hnb pair in
theorem wrapActualAll {n : ℕ} {p : Formula (n+1)}
    (P : ActualMarkedFormulaRead.{u} (E:=E) nums B p) :
    Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B p.allOne) := by
  obtain ⟨notP⟩ := wrapActualNeg H parser tags hn hb hnb pair P
  obtain ⟨existsNot⟩ := wrapActualExists H parser tags hn hb hnb pair notP
  exact wrapActualNeg H parser tags hn hb hnb pair existsNot

include H parser tags hn hb hnb pair in
theorem closeUniversalFinite {n : ℕ} {p : Formula n}
    (P : ActualMarkedFormulaRead.{u} (E:=E) nums B p) :
    Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B p.universalClosure) := by
  revert p
  induction n with
  | zero =>
    intro _ read
    exact ⟨read⟩
  | succ n ih =>
    intro p read
    obtain ⟨one⟩ := wrapActualAll H parser tags hn hb hnb pair read
    exact @ih _ one

include H parser tags hn hb hnb pair ins in
/-- The four literal printed graph axioms are genuine closed
original formulas of one admissible, physically defined theory.
Their finite arities and typed quantifier order are unchanged. -/
theorem actual_finitePair_graph_seed_legal :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B 0
      ({graphTotalAxiom} ∪ {graphFunctionalAxiom} ∪ {graphInjectiveAxiom} ∪
        {graphNonSurjectiveAxiom})) := by
  have neg {n : ℕ} {f : Formula n} (P : ActualMarkedFormulaRead.{u} (E:=E) nums B f) :=
    wrapActualNeg H parser tags hn hb hnb pair P
  have readExists {n : ℕ} {f : Formula (n+1)} (P : ActualMarkedFormulaRead.{u} (E:=E) nums B f) :=
    wrapActualExists H parser tags hn hb hnb pair P
  have allUp {n : ℕ} {f : Formula (n+1)} (P : ActualMarkedFormulaRead.{u} (E:=E) nums B f) :=
    wrapActualAll H parser tags hn hb hnb pair P
  have conjunction {n : ℕ} {f g : Formula n}
      (P : ActualMarkedFormulaRead.{u} (E:=E) nums B f) (Q : ActualMarkedFormulaRead.{u} (E:=E) nums B g) :=
    wrapActualAnd H parser tags hn hb hnb pair ins P Q
  have implication {n : ℕ} {f g : Formula n}
      (P : ActualMarkedFormulaRead.{u} (E:=E) nums B f) (Q : ActualMarkedFormulaRead.{u} (E:=E) nums B g) :=
    wrapActualImp H parser tags hn hb hnb pair ins P Q
  have close {n : ℕ} {f : Formula n} (P : ActualMarkedFormulaRead.{u} (E:=E) nums B f) :=
    closeUniversalFinite H parser tags hn hb hnb pair P
  have edge {n : ℕ} (a b : Fin n) :
      Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B (Formula.finiteEdge a b)) :=
    actual_relation_read H parser tags hn hb hnb pair ins 4 (![a,b] : Fin 2→Fin n)
  have eq {n : ℕ} (a b : Fin n) := actual_equality_read H parser tags hn hb hnb pair ins a b
  have legal (f : Formula 0) (P : ActualMarkedFormulaRead.{u} (E:=E) nums B f) :=
    ActualOriginalAdmittedTheory.singleton_exists H pair f P.typed P.marked P.truth
  obtain ⟨e01⟩ := edge (0:Fin 2) 1
  obtain ⟨some01⟩ := readExists e01
  obtain ⟨total⟩ := allUp some01
  obtain ⟨f01⟩ := edge (0:Fin 3) 1
  obtain ⟨f02⟩ := edge (0:Fin 3) 2
  obtain ⟨f12⟩ := edge (1:Fin 3) 2
  obtain ⟨fAnd⟩ := conjunction f01 f02
  obtain ⟨fEq⟩ := eq (1:Fin 3) 2
  obtain ⟨fImp⟩ := implication fAnd fEq
  obtain ⟨func⟩ := close fImp
  obtain ⟨iAnd⟩ := conjunction f02 f12
  obtain ⟨iEq⟩ := eq (0:Fin 3) 1
  obtain ⟨iImp⟩ := implication iAnd iEq
  obtain ⟨inj⟩ := close iImp
  obtain ⟨backwards⟩ := edge (1:Fin 2) 0
  obtain ⟨notBack⟩ := neg backwards
  obtain ⟨missAll⟩ := allUp notBack
  obtain ⟨miss⟩ := readExists missAll
  obtain ⟨t⟩ := legal graphTotalAxiom total
  obtain ⟨f⟩ := legal graphFunctionalAxiom func
  obtain ⟨i⟩ := legal graphInjectiveAxiom inj
  obtain ⟨m⟩ := legal graphNonSurjectiveAxiom miss
  obtain ⟨tf⟩ := t.union_exists f pair
  obtain ⟨tfi⟩ := tf.union_exists i pair
  exact tfi.union_exists m pair

end ActualMarkedFormulaRead
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.actual_finitePair_graph_seed_legal
