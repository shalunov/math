import IUGregoryFinitePairArityExternalStock

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- The seeded pair must remember the original closed sentence, not
the potentially non-admissible complete theory of the old model.
Old symbols are shifted exactly by the five reserved symbols. -/
def witnessedFinitePairTheory (P : SubformulaFragment) (sigma : Formula 0) : Set (Formula 0) :=
  insert (sigma.changeTape (·+5)) (typedFiniteExpansionPairTheory P)

theorem witnessedFinitePairTheory_canonical {D : Type u} (P : SubformulaFragment) (sigma : Formula 0)
    (R : RelationTape D) (C : FiniteTapeCodec D) (E : D→D→Prop)
    (h : theoryRealizes (finiteExpansionPairTheory P) (C.expand (R.addEdge E)) Fin.elim0)
    (hSigma : sigma.realize R Fin.elim0) :
    theoryRealizes (witnessedFinitePairTheory P sigma) (C.expand (R.addEdge E)) Fin.elim0 := by
  intro p hp
  rcases Set.mem_insert_iff.mp hp with e|h'
  · subst p
    exact (sigma.realize_changeTape R _ _ (C.expand_addEdge_old R E) Fin.elim0).mpr hSigma
  · exact typedFiniteExpansionPairTheory_canonical P R C E h _ h'

theorem witnessedFinitePairTheory_recovers {D : Type u} (P : SubformulaFragment) (sigma : Formula 0)
    (I : RelationTape D) (h : theoryRealizes (witnessedFinitePairTheory P sigma) I Fin.elim0) :
    ∃ (C : FiniteTapeCodec D) (E : D→D→Prop),
      let R := finitePairBaseReduct D I
      C.expand (R.addEdge E)=I ∧ sigma.realize R Fin.elim0 ∧
        theoryRealizes (finiteExpansionPairTheory P) I Fin.elim0 := by
  let R := finitePairBaseReduct D I
  have hArity : theoryRealizes (typedFiniteExpansionPairTheory P) I Fin.elim0 :=
    fun p hp=>h p (Or.inr hp)
  obtain ⟨C,E,heq,hTheory⟩ := typedFiniteExpansionPairTheory_recovers P R I rfl hArity
  refine ⟨C,E,heq,?_,heq ▸ hTheory⟩
  have h0 := h _ (Or.inl rfl)
  rw [← heq] at h0
  exact (sigma.realize_changeTape R _ _ (C.expand_addEdge_old R E) Fin.elim0).mp h0

/-- Encode the entire actual witnessed pair as only four additional
predicates over pure equality. This avoids treating the first given
model's complete fragment theory as an admissible syntactic input. -/
def bootstrapFinitePairTheory (P : SubformulaFragment) (sigma : Formula 0) : Set (Formula 0) :=
  Formula.interpretFiniteTape '' witnessedFinitePairTheory P sigma

theorem bootstrapFinitePairTheory_exact {D : Type u} (P : SubformulaFragment) (sigma : Formula 0)
    (C : FiniteTapeCodec D) (R : RelationTape D) :
    theoryRealizes (bootstrapFinitePairTheory P sigma) (C.expand R) Fin.elim0 ↔
      theoryRealizes (witnessedFinitePairTheory P sigma) C.interpret Fin.elim0 := by
  constructor
  · intro h p hp
    exact (p.realize_interpretFiniteTape C R Fin.elim0).mp (h _ ⟨p,hp,rfl⟩)
  · intro h q hq
    obtain ⟨p,hp,e⟩ := hq
    rw [← e]
    exact (p.realize_interpretFiniteTape C R Fin.elim0).mpr (h p hp)

theorem bootstrapFinitePairTheory_exists {D : Type u} [Countable D] [Infinite D]
    (P : SubformulaFragment) (sigma : Formula 0) (R : RelationTape D)
    (C : FiniteTapeCodec D) (E : D→D→Prop) (emptyBase : RelationTape D)
    (h : theoryRealizes (finiteExpansionPairTheory P) (C.expand (R.addEdge E)) Fin.elim0)
    (hSigma : sigma.realize R Fin.elim0) :
    ∃ outer : FiniteTapeCodec D,
      theoryRealizes (bootstrapFinitePairTheory P sigma) (outer.expand emptyBase) Fin.elim0 := by
  obtain ⟨outer,heq⟩ := FiniteTapeCodec.represent_every_countable_infinite_tape (C.expand (R.addEdge E))
  refine ⟨outer,(bootstrapFinitePairTheory_exact P sigma outer emptyBase).mpr ?_⟩
  rw [heq]
  exact witnessedFinitePairTheory_canonical P sigma R C E h hSigma

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.witnessedFinitePairTheory_recovers
#print axioms InvariantsUniversality.GregoryFragment.bootstrapFinitePairTheory_exact
#print axioms InvariantsUniversality.GregoryFragment.bootstrapFinitePairTheory_exists
