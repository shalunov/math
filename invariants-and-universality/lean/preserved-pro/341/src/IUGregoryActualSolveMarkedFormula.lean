import IUGregoryActualNamedSchedulerBasis
import IUGregoryActualMarkedOrdinaryDecisionSemantic
import IUGregoryActualMarkedWitnessForcing

open Set Function

namespace InvariantsUniversality.GregoryFragment.NamedCommitment

/-- The one fair marked-formula step: decide the sign at its actual
old name tuple, refine only when a witness or a real failed child
is necessary, and keep the original sign and the same old names. -/
theorem solve_actual_marked_formula_at
    {D : Type} (R : RelationTape D) {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {n : ℕ}
    (F : ActualNamedSchedulerBasis E nums) (rawWF : WellFounded (rawMem E))
    (atLabel : F.basis.atom=nums 0) (_idLabel : F.basis.eqSym=nums 0)
    (negLabel : F.basis.neg=nums 1) (binderLabel : F.basis.binder=nums 2)
    (allLabel : F.basis.all=nums 3)
    (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (sat : ∀ n J (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J),
      ∀ check : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
        (RawBank.originalMarkedSubformulaFragment wf parser F.basis.standard.nat_injective)
        n J T.typeRoots,check.Q.holds R)
    (A : NamedCommitment (RawBank.originalMarkedSubformulaFragment wf parser F.basis.standard.nat_injective)
      finitePairBaseReduct R (fun n Γ=>Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ)))
    (pos : 0<A.width) (j : Fin n→Fin A.width) (p : Formula n)
    (hp : p∈(RawBank.originalMarkedSubformulaFragment wf parser F.basis.standard.nat_injective).formulas n) :
    ∃ Z : NamedCommitment (RawBank.originalMarkedSubformulaFragment wf parser F.basis.standard.nat_injective)
      finitePairBaseReduct R (fun n Γ=>Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ)),
      Z.Refines A ∧ Z.FormulaSolved p (A.names ∘ j) := by
  let K := F.basis
  let H := K.standard
  let M := rawMem E
  have tags : DirectSyntaxTags M (nums 0) K.unary (nums 3) := by
    simpa only [K,atLabel,allLabel] using K.tags
  have hn : M (nums 1) K.unary := by simpa only [K,negLabel] using K.negUnary
  have hb : M (nums 2) K.unary := by simpa only [K,binderLabel] using K.binderUnary
  have hnb : nums 1≠nums 2 := by simpa only [K,negLabel,binderLabel] using K.negBinder
  obtain ⟨Z,refines,sign⟩ := decide_actual_marked_sign_at R H wf parser tags hn hb hnb K.extensional
    rawWF K.pair K.coll K.sep K.union K.ins A p hp j
  obtain ⟨old,kept,hOld⟩ := refines
  have hRef : Z.Refines A := ⟨old,kept,hOld⟩
  let j' := old ∘ j
  have names : Z.names ∘ j'=A.names ∘ j := by
    change (Z.names ∘ old) ∘ j=A.names ∘ j
    rw [kept]
  have zpos : 0<Z.width := lt_of_le_of_lt (Nat.zero_le _) (old ⟨0,pos⟩).isLt
  cases p with
  | equal a b => exact ⟨Z,hRef,sign,True.intro⟩
  | relation l args => exact ⟨Z,hRef,sign,True.intro⟩
  | neg q => exact ⟨Z,hRef,sign,True.intro⟩
  | conjunction ps =>
    rcases sign with yes|no
    · exact ⟨Z,hRef,Or.inl yes,Or.inl yes⟩
    · have noNow : Z.Forces (Formula.conjunction ps).neg (Z.names ∘ j') := names.symm ▸ no
      obtain ⟨W,hW,k,hk⟩ := actual_forced_negative_child R H wf parser tags hn hb hnb K.extensional
        rawWF K.pair K.coll K.sep K.union K.ins sat Z zpos ps j' hp noNow
      exact ⟨W,refines_trans hW hRef,Or.inr (no.mono hW),Or.inr ⟨k,names ▸ hk⟩⟩
  | existsOne q =>
    rcases sign with yes|no
    · have yesNow : Z.Forces q.existsOne (Z.names ∘ j') := names.symm ▸ yes
      obtain ⟨W,hW,a,ha⟩ := actual_forced_exists_body_witness R H wf parser tags hn hb hnb K.extensional
        rawWF K.pair K.coll K.sep K.union K.ins sat Z j' hp yesNow
      exact ⟨W,refines_trans hW hRef,Or.inl (yes.mono hW),Or.inr ⟨a,names ▸ ha⟩⟩
    · exact ⟨Z,hRef,Or.inr no,Or.inl no⟩

end InvariantsUniversality.GregoryFragment.NamedCommitment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.solve_actual_marked_formula_at
