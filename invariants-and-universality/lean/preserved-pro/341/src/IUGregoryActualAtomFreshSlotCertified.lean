import IUGregoryActualRawFiniteSyntaxObjects
import IUGregoryNativeRawPairAndRunValueStock
import IUGregoryActualRawNumeralSuccessor
import IUGregoryCanonicalFragmentLanguageCore
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.VecNotation

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- Insert one free slot at the end of the base context. Old free
indices do not move; all already opened bound indices do. -/
def insertFreshArgumentSlot (base depth : ℕ) (i : Fin (base+depth)) :
    Fin ((base+1)+depth) :=
  if h : i.val<base then ⟨i.val,by omega⟩ else ⟨i.val+1,by have hBound := i.isLt; omega⟩

theorem insertFreshArgumentSlot_val (base depth : ℕ) (i : Fin (base+depth)) :
    (insertFreshArgumentSlot base depth i).val = if i.val<base then i.val else i.val+1 := by
  by_cases h : i.val<base <;> simp [insertFreshArgumentSlot,h]

theorem insertFreshArgumentSlot_castSucc (base depth : ℕ) (i : Fin (base+depth)) :
    insertFreshArgumentSlot base (depth+1) i.castSucc =
      (insertFreshArgumentSlot base depth i).castSucc := by
  apply Fin.ext
  rw [insertFreshArgumentSlot_val]
  change (if i.val<base then i.val else i.val+1)=(insertFreshArgumentSlot base depth i).val
  exact (insertFreshArgumentSlot_val base depth i).symm

theorem insertFreshArgumentSlot_last (base depth : ℕ) :
    insertFreshArgumentSlot base (depth+1) (Fin.last (base+depth)) =
      Fin.last ((base+1)+depth) := by
  apply Fin.ext
  rw [insertFreshArgumentSlot_val]
  change (if base+depth<base then base+depth else base+depth+1)=((base+1)+depth)
  rw [ite_eq_right (by omega)]
  omega

/-- The old bound coordinate and the new bound coordinate receive
the same witness. The newly inserted free coordinate is never read
as the old quantifier's bound slot. -/
theorem snoc_comp_insertFreshArgumentSlot {X : Type u} (base depth : ℕ)
    (t : Fin ((base+1)+depth)→X) (a : X) :
    Fin.snoc t a ∘ insertFreshArgumentSlot base (depth+1) =
      Fin.snoc (t ∘ insertFreshArgumentSlot base depth) a := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_ ) i
  · simp only [Function.comp_apply, Fin.snoc_last]
    exact (congrArg (Fin.snoc t a : Fin ((base+1)+(depth+1)) → X)
      (insertFreshArgumentSlot_last base depth)).trans (Fin.snoc_last _ _)
  · simp only [Function.comp_apply,insertFreshArgumentSlot_castSucc,Fin.snoc_castSucc]

namespace DeltaFormula

/-- Bounded decoder on literal numeral addresses: below the old
base use the very same numeral; otherwise use its actual successor. -/
def freshArgumentNumeralF : DeltaFormula 3 :=
  ((DeltaFormula.mem 1 0).and (.equal 2 1)).bOr
    ((DeltaFormula.mem 1 0).neg.and (actualNumeralSuccessorF 1 2))

theorem realize_freshArgumentNumeralF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (base i out : ℕ) :
    freshArgumentNumeralF.realize (rawMem E) ![nums base,nums i,out] ↔
      out=nums (if i<base then i else i+1) := by
  let R := rawMem E
  have inBase : R (nums i) (nums base) ↔ i<base := by
    refine H.member_nat_iff.trans ?_
    constructor
    · rintro ⟨j,hj,e⟩
      exact (H.nat_injective e).symm ▸ hj
    · intro h
      exact ⟨i,h,rfl⟩
  have next : (∀ x,R x out ↔ R x (nums i) ∨ x=nums i) ↔ out=nums (i+1) := by
    constructor
    · intro h
      exact ext _ _ (fun x=>(h x).trans (H.2.1 i x).symm)
    · rintro rfl
      exact H.2.1 i
  simp only [freshArgumentNumeralF,realize_bOr,DeltaFormula.realize,realize_actualNumeralSuccessorF]
  change ((R (nums i) (nums base) ∧ out=nums i) ∨
    (¬R (nums i) (nums base) ∧ (∀ x,R x out ↔ R x (nums i) ∨ x=nums i))) ↔ _
  rw [inBase,next]
  by_cases hi : i<base <;> simp [hi]

end DeltaFormula

/-- Actual atom-level fresh-slot translation. The new finite
argument graph is a real raw set and each of its numeric values is
certified by the bounded decoder. The old/new formula arguments
are definitionally the same after reading the chosen slot map. -/
theorem actual_atom_fresh_slot {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {omega atom l base depth k old : ℕ} {args : Fin k→Fin (base+depth)}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (insert : HasInternalInsert (rawMem E))
    (_stamp : TypedRawAtomTape (E:=E) nums old atom l args) :
    ∃ out,TypedRawAtomTape (E:=E) nums out atom l (insertFreshArgumentSlot base depth ∘ args) ∧
      (∀ j,DeltaFormula.freshArgumentNumeralF.realize (rawMem E)
        ![nums base,nums (args j),nums (insertFreshArgumentSlot base depth (args j))]) ∧
      ∀ (I : RelationTape D) (t : Fin ((base+1)+depth)→D),
        I k l (t ∘ (insertFreshArgumentSlot base depth ∘ args)) ↔
        I k l ((t ∘ insertFreshArgumentSlot base depth) ∘ args) := by
  obtain ⟨p,hp⟩ := H.actual_numeral_argument_atom_tape (atom:=atom) (sym:=l)
    pair insert (insertFreshArgumentSlot base depth ∘ args)
  refine ⟨p,hp,?_,fun _ _=>Iff.rfl⟩
  intro j
  apply (DeltaFormula.realize_freshArgumentNumeralF H ext _ _ _).mpr
  exact congrArg nums (insertFreshArgumentSlot_val base depth (args j))

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.snoc_comp_insertFreshArgumentSlot
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_freshArgumentNumeralF
#print axioms InvariantsUniversality.GregoryFragment.actual_atom_fresh_slot
