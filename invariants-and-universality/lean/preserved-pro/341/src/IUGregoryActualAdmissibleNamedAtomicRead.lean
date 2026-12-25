import IUGregoryActualAdmissibleNamedOccurrenceNegation
import IUGregoryActualAdmissibleNamedTupleComposition
import IUGregoryActualTypedMarkedAtomValidator

open Function
universe atomD

namespace InvariantsUniversality.GregoryFragment
namespace RawBank

/-- The actual typed physical pair atom labelled by the reserved
zero symbol is the equality of two named elements, not a relation
cell of the expanded tape. The two names come from the certified
slot graph composed with the actual assignment. -/
theorem rawNamedEqualityAtomValue
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    {D : Type atomD} (I : RelationTape D) (name : ℕ→D)
    {n root packet args assign : ℕ} (t : Fin n→ℕ) (e : Fin 2→Fin n)
    (hP : ModelsSetPair (rawMem E) packet root args)
    (hA : ModelsSetPair (rawMem E) args (nums n) assign)
    (hGraph : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) (fun i=>nums (t i)) assign)
    (hTyped : TypedRawAtomTape (E:=E) nums root (nums 0) (nums 0) e) :
    B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I name packet ↔
      name (t (e 0))=name (t (e 1)) := by
  rw [B.rawNamedOccurrenceValue_of_actual H wf I name t hP hA hGraph]
  have head := (parser.2 n root).1 2 (nums 0) e hTyped
  have codes : B.Codes (root+4) (Formula.relation (nums 0) e) := .relation head
  have eq := (B.formulaOfWF_codes wf n (root+4)).read_unique codes
  unfold markedSelectedFormula
  rw [eq]
  change (Formula.recoverPhysicalRelation nums (nums 0) e).realize I (name ∘ t) ↔ _
  rw [Formula.recoverRelation_at_ground_identity nums H.nat_injective e]
  rfl

/-- Ordinary positive labels, including legal nullary predicates,
read the original lower-indexed relation with its exact arity and
composed argument tuple. They do not enter the reserved zero arm. -/
theorem rawNamedOrdinaryAtomValue
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    {D : Type atomD} (I : RelationTape D) (name : ℕ→D)
    {n k root packet args assign : ℕ} (t : Fin n→ℕ) (e : Fin k→Fin n) (l : ℕ)
    (hP : ModelsSetPair (rawMem E) packet root args)
    (hA : ModelsSetPair (rawMem E) args (nums n) assign)
    (hGraph : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) (fun i=>nums (t i)) assign)
    (hTyped : TypedRawAtomTape (E:=E) nums root (nums 0) (nums (l+1)) e) :
    B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I name packet ↔
      I k l (name ∘ t ∘ e) := by
  rw [B.rawNamedOccurrenceValue_of_actual H wf I name t hP hA hGraph]
  have head := (parser.2 n root).1 k (nums (l+1)) e hTyped
  have codes : B.Codes (root+4) (Formula.relation (nums (l+1)) e) := .relation head
  have eq := (B.formulaOfWF_codes wf n (root+4)).read_unique codes
  unfold markedSelectedFormula
  rw [eq]
  change (Formula.recoverPhysicalRelation nums (nums (l+1)) e).realize I (name ∘ t) ↔ _
  rw [Formula.recoverRelation_at_original_symbol nums H.nat_injective e]
  rfl

end RawBank

/-- Semantic value is keyed only by the physical symbol, true arity,
and normalized finite graph of names. This is not a syntax identity
assertion about two raw source addresses. -/
def RawNamedAtomKeyValue {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {D : Type atomD}
    (I : RelationTape D) (name : ℕ→D) (label arity graph : ℕ) : Prop :=
  (∃ t : Fin 2→ℕ,label=nums 0 ∧ arity=nums 2 ∧
    ModelsIndexGraph (rawMem E) (fun i : Fin 2=>nums i.val) (fun i=>nums (t i)) graph ∧
      name (t 0)=name (t 1)) ∨
    ∃ (k l : ℕ) (t : Fin k→ℕ),label=nums (l+1) ∧ arity=nums k ∧
      ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i.val) (fun i=>nums (t i)) graph ∧
        I k l (name ∘ t)

namespace OmegaStandard

theorem namedAtomKeyValue_at_equality
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega graph : ℕ}
    (H : OmegaStandard E nums omega) {D : Type atomD} (I : RelationTape D) (name : ℕ→D)
    (t : Fin 2→ℕ) (h : ModelsIndexGraph (rawMem E) (fun i : Fin 2=>nums i.val) (fun i=>nums (t i)) graph) :
    RawNamedAtomKeyValue (E:=E) (nums:=nums) I name (nums 0) (nums 2) graph ↔
      name (t 0)=name (t 1) := by
  constructor
  · rintro (⟨s,_,_,hs,truth⟩|⟨k,l,s,hl,_,_,_⟩)
    · exact H.namedAssignmentGraph_unique hs h ▸ truth
    · exact (Nat.succ_ne_zero l (H.nat_injective hl).symm).elim
  · intro truth
    exact Or.inl ⟨t,rfl,rfl,h,truth⟩

theorem namedAtomKeyValue_at_ordinary
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega graph k l : ℕ}
    (H : OmegaStandard E nums omega) {D : Type atomD} (I : RelationTape D) (name : ℕ→D)
    (t : Fin k→ℕ) (h : ModelsIndexGraph (rawMem E) (fun i : Fin k=>nums i.val) (fun i=>nums (t i)) graph) :
    RawNamedAtomKeyValue (E:=E) (nums:=nums) I name (nums (l+1)) (nums k) graph ↔ I k l (name ∘ t) := by
  constructor
  · rintro (⟨s,hl,_,_,_⟩|⟨k',l',s,hl,hk,hs,truth⟩)
    · exact (Nat.succ_ne_zero l (H.nat_injective hl)).elim
    · have ek : k=k' := H.nat_injective hk
      have el : l=l' := Nat.succ.inj (H.nat_injective hl)
      subst k'
      subst l'
      exact H.namedAssignmentGraph_unique hs h ▸ truth
  · intro truth
    exact Or.inr ⟨k,l,t,rfl,rfl,h,truth⟩

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.rawNamedEqualityAtomValue
#print axioms InvariantsUniversality.GregoryFragment.RawBank.rawNamedOrdinaryAtomValue
