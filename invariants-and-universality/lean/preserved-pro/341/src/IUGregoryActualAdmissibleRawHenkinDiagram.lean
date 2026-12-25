import IUGregoryActualCanonicalFormulaRepresentatives
import IUGregoryActualFormedMarkedOriginalNotAnd

open Function
universe hemD

namespace InvariantsUniversality.GregoryFragment
namespace AdmissibleHenkin

/-- In the raw branch, signs are indexed by the actual physical root,
not by an arbitrary canonical choice of external formula with that
meaning. Two equal-looking raw codes need not be chosen identically.
The typed syntax induction will prove their agreement in the model. -/
structure RawHenkinNamedDiagram (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) where
  eqv : ℕ→ℕ→Prop
  equality : Equivalence eqv
  atomic : RelationTape ℕ
  respects : ∀ k l (s t : Fin k→ℕ), (∀ i,eqv (s i) (t i)) →
    (atomic k l s ↔ atomic k l t)
  yes : (n : ℕ)→ℕ→(Fin n→ℕ)→Prop
  equal_at : ∀ {n root} (e : Fin 2→Fin n) (t : Fin n→ℕ),
    TypedRawAtomTape (E:=E) nums root (nums 0) (nums 0) e →
    (yes n root t ↔ eqv (t (e 0)) (t (e 1)))
  relation_at : ∀ {n k root} (l : ℕ) (e : Fin k→Fin n) (t : Fin n→ℕ),
    TypedRawAtomTape (E:=E) nums root (nums 0) (nums (l+1)) e →
    (yes n root t ↔ atomic k l (t ∘ e))
  neg_at : ∀ {n root child} (t : Fin n→ℕ),
    ModelsSetPair (rawMem E) root (nums 1) child →
    (yes n root t ↔ ¬yes n child t)
  all_at : ∀ {n root body} (t : Fin n→ℕ),
    ModelsSetPair (rawMem E) root (nums 3) body →
    (yes n root t ↔ ∀ child,rawMem E child body→yes n child t)
  exists_at : ∀ {n root child} (t : Fin n→ℕ),
    ModelsSetPair (rawMem E) root (nums 2) child →
    (yes n root t ↔ ∃ a,yes (n+1) child (Fin.snoc t a))

namespace RawHenkinNamedDiagram

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (H : RawHenkinNamedDiagram E nums)

def groundSetoid : Setoid ℕ := ⟨H.eqv,H.equality⟩
abbrev Carrier := Quotient H.groundSetoid
def name : ℕ→H.Carrier := Quotient.mk H.groundSetoid

theorem name_onto : Surjective H.name := by
  intro point
  refine Quotient.inductionOn point ?_
  intro a
  exact ⟨a,rfl⟩

theorem name_eq_iff (a b : ℕ) : H.name a=H.name b ↔ H.eqv a b :=
  ⟨Quotient.exact,@Quotient.sound ℕ H.groundSetoid a b⟩

def tape : RelationTape H.Carrier :=
  fun k l v=>∃ t : Fin k→ℕ,H.name ∘ t=v ∧ H.atomic k l t

theorem named_atom_exact (k l : ℕ) (t : Fin k→ℕ) :
    H.tape k l (H.name ∘ t) ↔ H.atomic k l t := by
  constructor
  · rintro ⟨s,eq,read⟩
    apply (H.respects k l s t (fun i=>(H.name_eq_iff _ _).mp (congrFun eq i))).mp read
  · intro h
    exact ⟨t,rfl,h⟩

/-- This induction follows the *actual typed physical shape* and
the selected original fragment. In particular the conjunction
checks all true raw children, and the existential uses the
surjection onto the constructed quotient, not onto an arbitrary
provisional carrier in the soundness direction. -/
theorem marked_root_true_iff
    {omega : ℕ} (O : OmegaStandard E nums omega)
    (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    {base depth root : ℕ} (typ : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3)
      base depth root)
    (mark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+depth) (root+4))
    (t : Fin (base+depth)→ℕ) :
    (B.markedSelectedFormula wf nums (base+depth) root).realize H.tape (H.name ∘ t) ↔
      H.yes (base+depth) root t := by
  induction typ with
  | @atomNode d x k symbol e formed =>
    have inst := (parser.2 (base+d) x).1 k symbol e formed
    have allowed := mark.root inst
    have code : B.Codes (x+4) (Formula.relation symbol e) := .relation inst
    have eq := (B.formulaOfWF_codes wf (base+d) (x+4)).read_unique code
    unfold RawBank.markedSelectedFormula
    rw [eq]
    change (Formula.recoverPhysicalRelation nums symbol e).realize H.tape (H.name ∘ t) ↔ H.yes (base+d) x t
    rcases allowed with ⟨l,rfl⟩|⟨rfl,rfl⟩
    · rw [Formula.recoverRelation_at_original_symbol nums O.nat_injective e]
      change H.tape k l (H.name ∘ (t ∘ e)) ↔ _
      exact (H.named_atom_exact k l (t ∘ e)).trans (H.relation_at l e t formed).symm
    · rw [Formula.recoverRelation_at_ground_identity nums O.nat_injective e]
      exact (H.name_eq_iff _ _).trans (H.equal_at e t formed).symm
  | @negNode d x child formed hChild ih =>
    have inst := (parser.2 (base+d) x).2.1 child formed
    have childMark := mark.below (show B.Depends (base+d,child+4) (base+d,x+4) from by
      simp [RawBank.Depends,inst])
    have code : B.Codes (x+4) (.neg (B.formulaOfWF wf (base+d) (child+4))) :=
      .neg inst (B.formulaOfWF_codes wf (base+d) (child+4))
    have eq := (B.formulaOfWF_codes wf (base+d) (x+4)).read_unique code
    unfold RawBank.markedSelectedFormula
    rw [eq]
    exact (not_congr (ih childMark t)).trans (H.neg_at t formed).symm
  | @binderNode d x child formed hChild ih =>
    have inst := (parser.2 (base+d) x).2.2.1 child formed
    have childMark := mark.below (show B.Depends (base+(d+1),child+4) (base+d,x+4) from by
      simp [RawBank.Depends,inst,Nat.add_assoc])
    have code : B.Codes (x+4) (.existsOne (B.formulaOfWF wf (base+(d+1)) (child+4))) :=
      .existsOne inst (B.formulaOfWF_codes wf (base+(d+1)) (child+4))
    have eq := (B.formulaOfWF_codes wf (base+d) (x+4)).read_unique code
    unfold RawBank.markedSelectedFormula
    rw [eq]
    change (∃ a : H.Carrier,(B.markedSelectedFormula wf nums (base+(d+1)) child).realize
      H.tape (Fin.snoc (H.name ∘ t) a)) ↔ H.yes (base+d) x t
    rw [H.exists_at t formed]
    have extend (a : ℕ) : H.name ∘ Fin.snoc t a=Fin.snoc (H.name ∘ t) (H.name a) := by
      funext i
      refine Fin.lastCases ?_ (fun j=>?_) i <;>
        simp only [Function.comp_apply,Fin.snoc_last,Fin.snoc_castSucc]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨j,rfl⟩ := H.name_onto a
      exact ⟨j,(ih childMark _).mp ((extend j).symm ▸ ha)⟩
    · rintro ⟨j,hj⟩
      exact ⟨H.name j,extend j ▸ (ih childMark _).mpr hj⟩
  | @allNode d x body formed hChildren ih =>
    have read := B.marked_conjunction_read_at_formed_pair.{0} wf parser formed H.Carrier H.tape (H.name ∘ t)
    rw [read,H.all_at t formed]
    obtain ⟨inst,roster⟩ := (parser.2 (base+d) x).2.2.2.1 body formed
    refine forall_congr' (fun p=>imp_congr_right (fun hp=>?_))
    have hDep : B.Depends (base+d,p+4) (base+d,x+4) := by
      simpa only [RawBank.Depends,inst] using
        (show ∃ i : ℕ,(base+d,p+4)=(base+d,B.conjunct (base+d) (x+4) i) from
          ⟨p,by rw [roster p,ite_eq_left hp]⟩)
    exact ih p hp (mark.below hDep) t

end RawHenkinNamedDiagram
end AdmissibleHenkin
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.RawHenkinNamedDiagram.marked_root_true_iff
