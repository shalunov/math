import IUGregoryActualDirectFalseTapeClosedRun

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- Represent an arbitrary finite equality assignment by actual
numerals strictly below its width. At width zero the tuple is empty;
the checked binder rule still has the fresh numeral zero. -/
theorem finite_assignment_numeral_profile {D : Type u} {n : ℕ} (s : Fin n→D) :
    ∃ t : Fin n→ℕ,(∀ i,t i<n) ∧ SameEqualityProfile s t := by
  let x (i : Fin n) : Set.range s := ⟨s i,⟨i,rfl⟩⟩
  let rep (v : Set.range s) : Fin n := Classical.choose v.2
  have reads (i : Fin n) : s (rep (x i))=s i := Classical.choose_spec (x i).2
  let t (i : Fin n) : ℕ := (rep (x i)).val
  refine ⟨t,fun i=>(rep (x i)).isLt,?_⟩
  intro i j
  constructor
  · intro eq
    exact congrArg (fun v : Set.range s=>(rep v).val) (Subtype.ext eq)
  · intro eq
    have e : rep (x i)=rep (x j) := Fin.ext eq
    exact (reads i).symm.trans ((congrArg s e).trans (reads j))

namespace RawBank

variable {D : Type u} [Infinite D]
variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary base : ℕ}
variable (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
variable (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
variable (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
variable (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
variable (union : HasInternalUnion (rawMem E))

include H ext parser tags hn hb hnb pair ins coll sep union in
/-- One finite physical assignment packet is chosen for the tuple,
before any formula or index is inspected. On every typed marked
physical root of that width, the single bounded falsity formula
accepts exactly when the original selected formula is false at
the literal same tuple on the given infinite carrier. -/
theorem actual_false_tape_refutation_packet (s : Fin (base+0)→D) :
    ∃ param,∀ p,
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base 0 p→
      B.UsesOnlySymbols (OriginalNumeralSymbol nums) (base+0) (p+4)→
      ((∃ c,DeltaFormula.actualFalseTapeRefutationF.realize (rawMem E) ![param,p,c]) ↔
        ¬ (B.markedSelectedFormula wf nums (base+0) p).realize (falseOriginalTape D) s) := by
  let R := rawMem E
  let I := ActualFalsePhysicalTape nums
  have ne : nums 0≠nums 1 := fun eq=>(by decide : 0≠1) (H.nat_injective eq)
  have empty (a : ℕ) : ¬R a (nums 0) := fun h=>Bool.false_ne_true ((H.1 a).symm.trans h)
  obtain ⟨t,bounded,profile⟩ := finite_assignment_numeral_profile s
  obtain ⟨env,hEnv⟩ := actual_finite_index_graph R (nums 0) empty ins pair
    (fun i : Fin (base+0)=>nums i) (fun i=>nums (t i))
  have assign : ActualCodeValuation (E:=E) nums t env := ⟨bounded,hEnv⟩
  obtain ⟨assignment,hAssignment⟩ := pair (nums (base+0)) env
  obtain ⟨parameter,hP⟩ := pair omega assignment
  refine ⟨parameter,fun p typed mark=>?_⟩
  have acc := RawBank.typed_physical_formula_child_accessible H parser wf typed
  have semanticRead :
      OriginalPhysicalTrue (E:=E) nums base I 0 p t ↔
        (B.markedSelectedFormula wf nums (base+0) p).realize (falseOriginalTape D) s := by
    have literal := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb typed mark
      (addressEqualityTape nums (falseOriginalTape D))
      (fun a=>addressEqualityTape_at nums H.nat_injective (falseOriginalTape D) 0 a) s
    rw [originalAddressTape_false_original H D] at literal
    exact (B.actual_false_tape_marked_assignment_profile H wf parser tags hn hb hnb
      typed mark t s profile.swap).trans literal
  have verdict (key out bank rows : ℕ)
      (hK : ModelsSetPair R key p assignment)
      (hChart : RawRunChart R DeltaFormula.actualFalseTapeInstructionF omega bank rows)
      (hRow : RawRunValue R rows key out) :
      (out=nums 0 ∨ out=nums 1) ∧
        (out=nums 1 ↔ (B.markedSelectedFormula wf nums (base+0) p).realize (falseOriginalTape D) s) := by
    have loc : RawValuationKey R key p (nums (base+0)) env := ⟨assignment,hK,hAssignment⟩
    have h := TypedFalseTapeVerdict.of_closed_actual_chart (base:=base)
      H wf ext parser tags hn hb hnb loc acc hChart hRow 0 p assignment env t
      hK hAssignment typed mark assign
    exact ⟨h.1,h.2.trans semanticRead⟩
  constructor
  · rintro ⟨c,hc⟩ trueAt
    obtain ⟨key,packet,_,hK,bank,rows,_,hChart,hRow⟩ :=
      (DeltaFormula.realize_actualFalseTapeRefutationF H ext hP).mp hc
    exact ne ((verdict key (nums 0) bank rows hK hChart hRow).2.mpr trueAt)
  · intro falseAt
    obtain ⟨key,hKey⟩ := pair p assignment
    have loc : RawValuationKey R key p (nums (base+0)) env := ⟨assignment,hKey,hAssignment⟩
    have good : TypedFalseTapeKey E nums B base key :=
      ⟨0,p,assignment,env,t,hKey,hAssignment,typed,mark,assign⟩
    obtain ⟨out,packet,bank,rows,hPacket,hChart,hRow⟩ :=
      TypedFalseTapeKey.actual_run_exists H ext parser pair ins coll sep union loc acc good
    have h := verdict key out bank rows hKey hChart hRow
    have e : out=nums 0 := h.1.elim id (fun e=>(falseAt (h.2.mp e)).elim)
    obtain ⟨c,hC⟩ := pair key packet
    exact ⟨c,(DeltaFormula.realize_actualFalseTapeRefutationF H ext hP).mpr
      ⟨key,packet,hC,hKey,bank,rows,hPacket,hChart,e ▸ hRow⟩⟩

end RawBank

/-- The exact original marked indexed test on the infinite
all-relations-false base is obtained directly by native bounded
refutation and one physical common cut. No semantic collection,
pure-erasure reader, or moved indexed theorem is assumed. -/
theorem original_false_tape_saturated_actual
    {D : Type} [Infinite D] {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n J : ℕ}
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (P : SubformulaFragment) (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J)
    (check : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums P n J T.typeRoots)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (ins : HasInternalInsert (rawMem E)) :
    check.Q.holds (falseOriginalTape D) := by
  refine original_false_tape_saturated_from_actual_refutation H wf P T check pair coll sep union ins
    DeltaFormula.actualFalseTapeRefutationF ?_
  intro s
  obtain ⟨param,reads⟩ := RawBank.actual_false_tape_refutation_packet (D:=D) (base:=n+1)
    H wf ext parser tags hn hb hnb pair ins coll sep union s
  refine ⟨param,?_⟩
  intro i hi p hp
  obtain ⟨y,z,hq⟩ := hp
  obtain ⟨typed,marked⟩ := T.typedMarked i hi p y z hq
  exact reads p typed marked

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.finite_assignment_numeral_profile
#print axioms InvariantsUniversality.GregoryFragment.RawBank.actual_false_tape_refutation_packet
#print axioms InvariantsUniversality.GregoryFragment.original_false_tape_saturated_actual
