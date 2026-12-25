import IUGregoryFinitePairSeed
import IUGregoryRelocateCountableSuccessor

open Set Function
open scoped Classical
universe u v w w'

namespace InvariantsUniversality.GregoryFragment

def finitePairBaseReduct : TapeReduct.{u} :=
  fun _ T k l t => T k (l+5) t

theorem finitePairBaseReduct_exact {D : Type u} (R : RelationTape D)
    (C : FiniteTapeCodec D) (E : D → D → Prop) :
    finitePairBaseReduct D (C.expand (R.addEdge E)) = R := by
  funext k l t
  exact propext (C.expand_addEdge_old R E k l t)

/-- A precise conditional direction of Gregory's model argument.
The only extension input is actual same-carrier finite-language
resplendence for the fixed seeded theory, including saturation of
the interpreted second reduct. Neither existence of proper successors
nor of an uncountable model is a hypothesis. The genuine admissible
set proof of the displayed resplendence input is not part of this lemma. -/
theorem uncountable_model_from_finite_pair_resplendence
    {D X : Type u} {P : SubformulaFragment} {W : Type v}
    {arity : W → ℕ} {J : W → Type w} {K : W → Type w'}
    {Q : ∀ w, UniformSaturationTest P (arity w) (J w) (K w)}
    (ex : ∀ w, (Q w).ExactRead.{u})
    (sub : ∀ w j, (Q w).types j ⊆ P.formulas (arity w+1))
    (hAtoms : ∀ k l, (Formula.relation (n:=k) (k:=k) l id) ∈ P.formulas k)
    (hD : ¬ Countable D)
    (R₀ : RelationTape X) (C₀ : FiniteTapeCodec X) (E₀ : X → X → Prop)
    (hPair : theoryRealizes (finiteExpansionPairTheory P) (C₀.expand (R₀.addEdge E₀)) Fin.elim0)
    (M₀ : FragmentModelOn D P)
    (hM₀ : M₀ ∈ FragmentModelOn.SaturatedModels (fun p => p.realize R₀ Fin.elim0) arity Q)
    (resplendence : ∀ M ∈ FragmentModelOn.SaturatedModels (D:=D)
          (fun p => p.realize R₀ Fin.elim0) arity Q, M.domain.Countable →
        AcceptableCommitment P finitePairBaseReduct M.tape (finiteExpansionPairTheory P) Fin.elim0 →
      ∃ (C : FiniteTapeCodec M.domain) (E : M.domain → M.domain → Prop),
        theoryRealizes (finiteExpansionPairTheory P) (C.expand (M.tape.addEdge E)) Fin.elim0 ∧
          ∀ w, (Q w).holds C.interpret) :
    ∃ M ∈ FragmentModelOn.SaturatedModels (fun p => p.realize R₀ Fin.elim0) arity Q,
      M₀ ≤ M ∧ ¬ M.domain.Countable := by
  refine FragmentModelOn.uncountable_member_of_countable_extension ex sub M₀ hM₀
    (fun M hM hCount => ?_)
  have hOld : AcceptableCommitment P finitePairBaseReduct M.tape (finiteExpansionPairTheory P)
      Fin.elim0 := by
    apply seed_transfer_of_same_fragment_sentences P finitePairBaseReduct _ _ _ hPair
    rw [finitePairBaseReduct_exact]
    exact fun p hp => ((hM.1 p hp).symm)
  obtain ⟨C,E,hE,hSat⟩ := resplendence M hM hCount hOld
  obtain ⟨e,hInj,hNs,_,hElem⟩ := (finiteExpansionPairTheory_exact P M.tape C E).mp hE
  exact FragmentModelOn.relocate_saturated_countable_successor hD M hM hCount C.interpret e hInj hNs
    (fun k l t => hElem k (.relation (k:=k) l id) (hAtoms k l) t) hElem hSat

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.uncountable_model_from_finite_pair_resplendence
