import Mathlib.Tactic.FinCases
import IUGregoryActualElementarityBoundedGraphPairsSyntax
import IUGregoryActualUpperLiteralReadComposites

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace OmegaStandard

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary n root proofs : ℕ} {B : RawBank}
variable (H : OmegaStandard E nums omega)
variable (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)

include H ext in
theorem actual_graph_pair_at_read (i : Fin n)
    (h : (DeltaFormula.rawActualGraphPairAtF 0 1 2 3 4 5 6 7 8 9).realize (rawMem E)
      (![omega,nums 0,nums 1,nums 2,nums 5,nums n,nums (n+n),nums i,root,proofs] : Fin 10→ℕ)) :
    TypedRawAtomTape (E:=E) nums root (nums 0) (nums 5)
      (![Fin.castAdd n i,Fin.natAdd n i] : Fin 2→Fin (n+n)) := by
  let R := rawMem E
  let t : Fin 10→ℕ := ![omega,nums 0,nums 1,nums 2,nums 5,nums n,nums (n+n),nums i,root,proofs]
  obtain ⟨target,_,cert,_,arith,g,frame,graph⟩ :=
    (DeltaFormula.realize_rawActualGraphPairAtF H ext 0 1 2 3 4 5 6 7 8 9 t rfl).mp h
  obtain ⟨a,b,ea,eb,ec⟩ := H.actual_natAdd_bounded_read_sound ext 0 1 2 3 4
    (![omega,nums n,nums i,target,cert] : Fin 5→ℕ) rfl arith
  have ha : n=a := H.nat_injective ea
  have hb' : i.val=b := H.nat_injective eb
  subst a
  subst b
  change target=nums (n+i) at ec
  subst target
  exact ⟨g,frame,rawLiteralFiniteGraph_iff_index_graph.mp graph⟩

include H ext parser tags hn hb hnb in
theorem actual_finite_graph_pairs_read
    (h : (DeltaFormula.rawActualGraphPairsF 0 1 2 3 4 5 6 7 8 9).realize (rawMem E)
      (![omega,nums 0,nums 1,nums 2,nums 3,nums 5,nums n,nums (n+n),root,proofs] : Fin 10→ℕ)) :
    ∃ A : ActualMarkedFormulaRead.{u} (E:=E) nums B (Formula.finiteGraphPairs n),A.root=root := by
  let R := rawMem E
  let t : Fin 10→ℕ := ![omega,nums 0,nums 1,nums 2,nums 3,nums 5,nums n,nums (n+n),root,proofs]
  let witness (i atom : ℕ) := (DeltaFormula.rawActualGraphPairAtF 0 1 2 3 4 5 6 7 8 9).realize R
    (![omega,nums 0,nums 1,nums 2,nums 5,nums n,nums (n+n),i,atom,proofs] : Fin 10→ℕ)
  obtain ⟨roster,hRoot,only,each⟩ :=
    (DeltaFormula.realize_rawActualGraphPairsF H ext 0 1 2 3 4 5 6 7 8 9 t rfl).mp h
  change ModelsSetPair (rawMem E) root (nums 3) roster at hRoot
  have atomRead (a : ℕ) (ha : R a roster) :
      ∃ i : Fin n,TypedRawAtomTape (E:=E) nums a (nums 0) (nums 5)
        (![Fin.castAdd n i,Fin.natAdd n i] : Fin 2→Fin (n+n)) := by
    obtain ⟨i,hi,hR⟩ := only a ha
    obtain ⟨j,hj,rfl⟩ := H.member_nat_iff.mp hi
    exact ⟨⟨j,hj⟩,H.actual_graph_pair_at_read ext ⟨j,hj⟩ hR⟩
  have childTyped (a : ℕ) (ha : R a roster) :
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) (n+n) 0 a := by
    obtain ⟨i,hA⟩ := atomRead a ha
    exact .atomNode hA
  have childMark (a : ℕ) (ha : R a roster) :
      B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (n+n) (a+4) := by
    obtain ⟨i,hA⟩ := atomRead a ha
    exact RawBank.mark_physical_atom parser hA (Or.inl ⟨4,rfl⟩)
  let read : ActualMarkedFormulaRead.{u} (E:=E) nums B (Formula.finiteGraphPairs n) :=
    ⟨root,.allNode hRoot childTyped,RawBank.mark_actual_conjunction_root parser hRoot childMark,by
      intro D I hEq t'
      change OriginalPhysicalTrue (E:=E) nums (n+n) I 0 root t' ↔ _
      have slots (i : Fin n) : t' ∘ ![Fin.castAdd n i,Fin.natAdd n i] = ![t' (Fin.castAdd n i),t' (Fin.natAdd n i)] := by funext u; fin_cases u <;> rfl
      rw [OriginalPhysicalTrue.conjunction_exact H parser tags hn hb hnb hRoot childTyped I t',
        Formula.realize_finiteGraphPairs_arbitrary]
      constructor
      · intro yes i
        obtain ⟨a,ha,hA⟩ := each (nums i) (H.member_nat_iff.mpr ⟨i,i.isLt,rfl⟩)
        have e := (OriginalPhysicalTrue.atom_exact (base:=n+n) (d:=0) H tags hn hb hnb (H.actual_graph_pair_at_read ext i hA) I t').mp (yes a ha)
        rw [slots i] at e
        exact e
      · intro yes a ha
        obtain ⟨i,hA⟩ := atomRead a ha
        apply (OriginalPhysicalTrue.atom_exact (base:=n+n) (d:=0) H tags hn hb hnb hA I t').mpr
        rw [slots i]
        exact yes i⟩
  exact ⟨read,rfl⟩

include H ext in
theorem actual_finite_graph_pairs_exists
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E)) (n : ℕ) :
    ∃ root proofs,(DeltaFormula.rawActualGraphPairsF 0 1 2 3 4 5 6 7 8 9).realize (rawMem E)
      (![omega,nums 0,nums 1,nums 2,nums 3,nums 5,nums n,nums (n+n),root,proofs] : Fin 10→ℕ) := by
  let R := rawMem E
  have empty (a : ℕ) : ¬R a (nums 0) := fun h=>Bool.false_ne_true ((H.1 a).symm.trans h)
  have ready (i : Fin n) :
      ∃ atom cert,
        (DeltaFormula.rawNatAddF 0 1 2 3 4).realize R ![omega,nums n,nums i,nums (n+i),cert] ∧
        TypedRawAtomTape (E:=E) nums atom (nums 0) (nums 5)
          (![Fin.castAdd n i,Fin.natAdd n i] : Fin 2→Fin (n+n)) := by
    obtain ⟨cert,arith⟩ := H.actual_rawNatAddCertificate_exists ext pair ins n i
    obtain ⟨atom,hA⟩ := H.actual_numeral_argument_atom_tape pair ins (atom:=nums 0) (sym:=nums 5)
      (![Fin.castAdd n i,Fin.natAdd n i] : Fin 2→Fin (n+n))
    refine ⟨atom,cert,?_,hA⟩
    exact (DeltaFormula.realize_rawNatAddF H ext 0 1 2 3 4 ![omega,nums n,nums i,nums (n+i),cert] rfl).mpr
      ⟨⟨(H.2.2 _).mpr ⟨n,rfl⟩,(H.2.2 _).mpr ⟨i,rfl⟩,(H.2.2 _).mpr ⟨n+i,rfl⟩⟩,arith⟩
  let row (i : Fin n) := Classical.choose (ready i)
  let c (i : Fin n) := Classical.choose (Classical.choose_spec (ready i))
  have spec (i : Fin n) := Classical.choose_spec (Classical.choose_spec (ready i))
  obtain ⟨rows,hRows⟩ := actual_finite_member_set R (nums 0) empty ins row
  obtain ⟨proofs,hProofs⟩ := actual_finite_member_set R (nums 0) empty ins c
  obtain ⟨root,hRoot⟩ := pair (nums 3) rows
  have calculated (i : Fin n) : (DeltaFormula.rawActualGraphPairAtF 0 1 2 3 4 5 6 7 8 9).realize R
      (![omega,nums 0,nums 1,nums 2,nums 5,nums n,nums (n+n),nums i,row i,proofs] : Fin 10→ℕ) := by
    let t : Fin 10→ℕ := ![omega,nums 0,nums 1,nums 2,nums 5,nums n,nums (n+n),nums i,row i,proofs]
    obtain ⟨g,hA,hG⟩ := (spec i).2
    have hVal : RawLiteralFiniteGraph R [(nums 0,nums i),(nums 1,nums (n+i))] g :=
      rawLiteralFiniteGraph_iff_index_graph.mpr hG
    exact (DeltaFormula.realize_rawActualGraphPairAtF H ext 0 1 2 3 4 5 6 7 8 9 t rfl).mpr
      ⟨nums (n+i),H.member_nat_iff.mpr ⟨n+i,(Fin.natAdd n i).isLt,rfl⟩,c i,
        (hProofs _).mpr ⟨i,rfl⟩,(spec i).1,g,hA,hVal⟩
  let t : Fin 10→ℕ := ![omega,nums 0,nums 1,nums 2,nums 3,nums 5,nums n,nums (n+n),root,proofs]
  refine ⟨root,proofs,(DeltaFormula.realize_rawActualGraphPairsF H ext 0 1 2 3 4 5 6 7 8 9 t rfl).mpr
    ⟨rows,hRoot,?_ ,?_⟩⟩
  · intro atom hA
    obtain ⟨i,rfl⟩ := (hRows atom).mp hA
    exact ⟨nums i,H.member_nat_iff.mpr ⟨i,i.isLt,rfl⟩,calculated i⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := H.member_nat_iff.mp hi
    let r : Fin n := ⟨j,hj⟩
    exact ⟨row r,(hRows _).mpr ⟨r,rfl⟩,calculated r⟩

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_finite_graph_pairs_read
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_finite_graph_pairs_exists
