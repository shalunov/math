import IUGregoryActualBoundedTypedConnectiveTruth
import IUGregoryActualTypedTotalWidthTransport
import IUGregoryActualCanonicalFormulaRepresentatives
import IUGregoryActualOriginalAddressEqualityTape
import IUGregoryActualMarkedFormulaRead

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

/-- Read a supplied actual ordinary atom with the original
relation index; no code construction or replacement needed. -/
def actualOrdinaryAtomAt {n k l root : ℕ} {args : Fin k→Fin n}
    (h : TypedRawAtomTape (E:=E) nums root (nums 0) (nums (l+1)) args) :
    ActualMarkedFormulaRead.{u} (E:=E) nums B (Formula.relation l args) where
  root := root
  typed := .atomNode h
  marked := RawBank.mark_physical_atom parser h (Or.inl ⟨l,rfl⟩)
  truth D I _ t := OriginalPhysicalTrue.atom_exact (base:=n) (d:=0) H tags hn hb hnb h I t

/-- Read a supplied literal two-child conjunction at its actual
physical address, allowing either child to occur twice in the
external presentation. -/
def actualAndAt {n p body : ℕ} {f g : Formula n}
    (A : ActualMarkedFormulaRead.{u} (E:=E) nums B f) (C : ActualMarkedFormulaRead.{u} (E:=E) nums B g)
    (shape : ModelsSetPair (rawMem E) p (nums 3) body)
    (children : ∀ q,rawMem E q body ↔ q=A.root ∨ q=C.root) :
    ActualMarkedFormulaRead.{u} (E:=E) nums B (f.gAnd g) := by
  have typed (q : ℕ) (hq : rawMem E q body) :
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 q := by
    rcases (children q).mp hq with e|e
    · exact e.symm ▸ A.typed
    · exact e.symm ▸ C.typed
  have mark (q : ℕ) (hq : rawMem E q body) :
      B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (q+4) := by
    rcases (children q).mp hq with e|e
    · exact e.symm ▸ A.marked
    · exact e.symm ▸ C.marked
  refine ⟨p,.allNode shape typed,RawBank.mark_actual_conjunction_root parser shape mark,?_⟩
  intro D I hEq t
  refine (OriginalPhysicalTrue.conjunction_exact H parser tags hn hb hnb shape typed I t).trans ?_
  rw [Formula.realize_gAnd]
  constructor
  · intro yes
    exact ⟨(A.truth D I hEq t).mp (yes _ ((children _).mpr (Or.inl rfl))),
      (C.truth D I hEq t).mp (yes _ ((children _).mpr (Or.inr rfl)))⟩
  · rintro ⟨yesF,yesG⟩ q hq
    rcases (children q).mp hq with e|e
    · exact e.symm ▸ (A.truth D I hEq t).mpr yesF
    · exact e.symm ▸ (C.truth D I hEq t).mpr yesG

/-- Read an actual binder at a supplied physical address. Its
child is the very old width-(n+1) root and retains its assignment. -/
def actualExistsAt {n root : ℕ} {f : Formula (n+1)}
    (A : ActualMarkedFormulaRead.{u} (E:=E) nums B f)
    (shape : ModelsSetPair (rawMem E) root (nums 2) A.root) :
    ActualMarkedFormulaRead.{u} (E:=E) nums B f.existsOne := by
  have typed := A.typed.as_existential_body
  refine ⟨root,.binderNode shape typed,RawBank.mark_actual_unary_wrapper true parser shape A.marked,?_⟩
  intro D I hEq t
  obtain ⟨q,code,_⟩ := A.typed.rawCodes_signed.{u} parser
  refine (OriginalPhysicalTrue.binder_exact H parser tags hn hb hnb shape typed I t).trans ?_
  refine exists_congr (fun a=>?_ )
  let s : Fin (n+1) → D := Fin.snoc t a
  exact (typed.true_sign_of_same_code parser H tags hn hb hnb code I s).trans
    ((A.typed.true_sign_of_same_code parser H tags hn hb hnb code I s).symm.trans (A.truth D I hEq s))

end ActualMarkedFormulaRead
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.actualOrdinaryAtomAt
#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.actualAndAt
#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.actualExistsAt
