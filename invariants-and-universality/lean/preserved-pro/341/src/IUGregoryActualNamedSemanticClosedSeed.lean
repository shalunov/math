import IUGregoryNamedClosedFairDriverStock

import IUGregoryActualSemanticFragmentCommitmentHelpers

open Set Function Filter
open scoped Classical
universe u v w w'

namespace InvariantsUniversality.GregoryFragment
namespace NamedCommitment

variable {D : Type u} {P B : SubformulaFragment} {R : RelationTape D}
variable {Legal : (n : ℕ)→Set (Formula n)→Prop}
local notation "State" => NamedCommitment P finitePairBaseReduct R Legal

/-- The physical reading is a semantic bank for the whole stage,
not a claim that each external formula choice is syntactically in
the fixed fragment. Every member of the bank is forced on the
same stage tuple and hence survives into the same final tape. -/
theorem readings_keeps_stage_of_semantic_bank
    (H : ℕ→State) (M : ∀ i,(H i).Reading)
    (hH : ∀ ⦃i j⦄,i≤j→(H j).Refines (H i)) (B : SubformulaFragment)
    (hc : (readings H M).Coherent atTop B)
    (hRead : ∀ i,∃ V : Set (Formula (H i).width),V ⊆ B.formulas (H i).width ∧
      ∀ (X : Type u) (I : RelationTape X) (t : Fin (H i).width→X),
        theoryRealizes (H i).theory I t ↔ theoryRealizes V I t)
    (i : ℕ) :
    theoryRealizes (H i).theory ((readings H M).finalTape atTop) (H i).names := by
  obtain ⟨V,hV,hReadAt⟩ := hRead i
  let G := readings H M
  apply (hReadAt D (G.finalTape atTop) (H i).names).mpr
  intro q hq
  have forced : (H i).Forces q (H i).names :=
    ⟨id,rfl,fun X I s hs=>((hReadAt X I s).mp hs) q hq⟩
  exact (G.realize_finalTape_iff_truth atTop B hc q (hV hq) _).mpr
    (readings_truth H M hH forced)

/-- A failed local request is used at the actual kept stage, not
assumed to persist in the moving provisional interpretations. -/
theorem readings_saturation_of_kept_stages
    (H : ℕ→State) (M : ∀ i,(H i).Reading)
    (hH : ∀ ⦃i j⦄,i≤j→(H j).Refines (H i)) (B : SubformulaFragment)
    (hc : (readings H M).Coherent atTop B)
    (kept : ∀ i,theoryRealizes (H i).theory ((readings H M).finalTape atTop) (H i).names)
    (hBase : finitePairBaseReduct D ((readings H M).finalTape atTop)=R)
    {n : ℕ} {J : Type w} {C : Type w'} (Q : UniformSaturationTest B n J C)
    (hTypes : ∀ j,Q.types j ⊆ B.formulas (n+1))
    (hJob : ∀ t,∃ i,(H i).TestServed Q t) :
    Q.holds ((readings H M).finalTape atTop) := by
  intro t hLocal
  obtain ⟨i,hi|⟨c,hBad⟩⟩ := hJob t
  · obtain ⟨j,a,h⟩ := hi
    refine ⟨j,a,fun p hp=>?_⟩
    refine ((readings H M).realize_finalTape_iff_truth atTop B hc p (hTypes j hp) _).mpr ?_
    exact readings_truth H M hH (h p hp)
  · exact (hBad _ hBase (kept i) (hLocal c)).elim

/-- The established one-roster scheduler with semantic banks. No
change to the old atom, exact tuple requests or stage coherence. -/
theorem fair_same_carrier_model_of_semantic_read_bank [Countable D] {W : Type v} [Countable W]
    (A : State) (hPos : 0<A.width) (B : SubformulaFragment)
    {arity : W→ℕ} {J : W→Type w} {C : W→Type w'}
    (suite : ∀ w, UniformSaturationTest B (arity w) (J w) (C w))
    (hRead : ∀ S : State,∃ V : Set (Formula S.width), V ⊆ B.formulas S.width ∧
      ∀ (X : Type u) (I : RelationTape X) (t : Fin S.width→X),
        theoryRealizes S.theory I t ↔ theoryRealizes V I t)
    (hFalse : ∀ n, UniformSemanticInFragment.{u} P (Formula.pureFalse n))
    (hTypes : ∀ w j, (suite w).types j ⊆ B.formulas (arity w+1))
    (names : ∀ a, Request (fun S : State=>a∈range S.names))
    (formulas : ∀ n (p : Formula n), p∈B.formulas n → ∀ t,
      Request (fun S : State=>S.FormulaSolved p t))
    (atoms : ∀ k l t, Request (fun S : State=>S.OldAtomSolved k l t))
    (tests : ∀ w t, Request (fun S : State=>S.TestServed (suite w) t)) :
    ∃ I : RelationTape D, finitePairBaseReduct D I=R ∧
      theoryRealizes A.theory I A.names ∧ ∀ w,(suite w).holds I := by
  let _ : Nonempty D := ⟨A.names ⟨0,hPos⟩⟩
  let _ (n : ℕ) : Countable (B.formulas n) := (B.countable n).to_subtype
  let K := Agenda (D:=D) B arity
  let _ : Countable K := inferInstanceAs (Countable (Agenda (D:=D) B arity))
  let _ : Nonempty K := ⟨.inl (A.names ⟨0,hPos⟩)⟩
  obtain ⟨e,he⟩ := exists_surjective_nat K
  let Q : K→State→Prop := fun k S =>
    match k with
    | .inl a => a∈range S.names
    | .inr (.inl ⟨_,p,t⟩) => S.FormulaSolved p.val t
    | .inr (.inr (.inl ⟨k,l,t⟩)) => S.OldAtomSolved k l t
    | .inr (.inr (.inr ⟨w,t⟩)) => S.TestServed (suite w) t
  have hTask : ∀ k, Request (Q k) := by
    rintro (a|⟨n,p,t⟩|⟨k,l,t⟩|⟨w,t⟩)
    · exact names a
    · exact formulas n p.val p.property t
    · exact atoms k l t
    · exact tests w t
  obtain ⟨H,hA,hH,finished⟩ := scheduled_countable A Q e he hTask
  have hWidth (i : ℕ) : 0<(H i).width := by
    obtain ⟨j,_,_⟩ := hH (Nat.zero_le i)
    let start : Fin (H 0).width := hA.symm ▸ (⟨0,hPos⟩ : Fin A.width)
    exact Nat.zero_lt_of_lt (j start).isLt
  let M (i : ℕ) : (H i).Reading := Classical.choice ((H i).hasReading_of_semantic_false (hWidth i) (hFalse _))
  let G := readings H M
  have hc : G.Coherent atTop B := readings_coherent H M hH B
    (fun a=>finished (.inl a)) (fun n p hp t=>finished (.inr (.inl ⟨n,⟨p,hp⟩,t⟩)))
  have hI : finitePairBaseReduct D (G.finalTape atTop)=R :=
    readings_base_exact H M hH (fun k l t=>finished (.inr (.inr (.inl ⟨k,l,t⟩))))
  have kept := fun i=>readings_keeps_stage_of_semantic_bank H M hH B hc (fun i=>hRead (H i)) i
  have hTheory := kept 0
  rw [hA] at hTheory
  refine ⟨G.finalTape atTop,hI,hTheory,fun w=>?_⟩
  exact readings_saturation_of_kept_stages H M hH B hc kept hI (suite w)
    (hTypes w) (fun t=>finished (.inr (.inr (.inr ⟨w,t⟩))))


/-- Start with the true closed seed and run the one actual schedule.
External enumerations may be different, but each stage has a bank
whose meaning on every original assignment is exactly its theory. -/
theorem fair_expansion_from_closed_seed_of_semantic_tests [Countable D] [Nonempty D]
    {W : Type v} [Countable W]
    {arity : W→ℕ} {J : W→Type w} {C : W→Type w'}
    (suite : ∀ w, UniformSaturationTest B (arity w) (J w) (C w))
    (Γ : Set (Formula 0)) (hΓ : Legal 0 Γ)
    (hAccept : AcceptableCommitment P finitePairBaseReduct R Γ Fin.elim0)
    (hRead : ∀ S : State,∃ V : Set (Formula S.width), V ⊆ B.formulas S.width ∧
      ∀ (X : Type u) (I : RelationTape X) (t : Fin S.width→X),
        theoryRealizes S.theory I t ↔ theoryRealizes V I t)
    (hFalse : ∀ n, UniformSemanticInFragment.{u} P (Formula.pureFalse n))
    (hTypes : ∀ w j,(suite w).types j ⊆ B.formulas (arity w+1))
    (hAll : ∀ n p,p∈P.formulas (n+1) → UniformSemanticInFragment.{u} P p.allOne)
    (hEqImp : ∀ n (t : Fin n→D) q,q∈P.formulas n →
      UniformSemanticInFragment.{u} P ((Formula.nameEqualityDiagram t).gImp q))
    (hAppend : ∀ (A : State) (a : D), Legal (A.width+1)
      (insert (Formula.nameEqualityDiagram (Fin.snoc A.names a)) (theoryWithFreshType A.theory ∅)))
    (hAtomTrue : ∀ (A : State) k l (j : Fin k→Fin A.width) q,q∈P.formulas A.width →
      UniformSemanticInFragment.{u} P ((Formula.relation l j).gImp q))
    (hAtomFalse : ∀ (A : State) k l (j : Fin k→Fin A.width) q,q∈P.formulas A.width →
      UniformSemanticInFragment.{u} P ((Formula.relation l j).neg.gImp q))
    (hAtomTrueLegal : ∀ (A : State) k l (j : Fin k→Fin A.width), Legal A.width
      (insert (Formula.relation (l+5) j) A.theory))
    (hAtomFalseLegal : ∀ (A : State) k l (j : Fin k→Fin A.width), Legal A.width
      (insert (Formula.relation (l+5) j).neg A.theory))
    (hFormula : ∀ n (p : Formula n), p∈B.formulas n → ∀ (A : State), 0<A.width → ∀ (j : Fin n→Fin A.width),
      ∃ Z : State,Z.Refines A ∧ Z.FormulaSolved p (A.names∘j))
    (hTest : ∀ w (A : State), 0<A.width → ∀ (j : Fin (arity w)→Fin A.width),
      ∃ Z : State,Z.Refines A ∧ Z.TestServed (suite w) (A.names∘j)) :
    ∃ I : RelationTape D, finitePairBaseReduct D I=R ∧
      theoryRealizes Γ I Fin.elim0 ∧ ∀ w,(suite w).holds I := by
  let start : State := closedSeed Γ hΓ hAccept
  let a : D := Classical.choice inferInstance
  obtain ⟨A,hStart,hPos⟩ := begin_with_one_old_name_semantic Γ hΓ hAccept a
    (hAll 0) (hAppend start a) (hEqImp _ _)
  have names (a' : D) : Request (fun S : State=>a'∈range S.names) :=
    ⟨fun S=>S.append_named_point_semantic a' (hAll _) (hAppend S a') (hEqImp _ _)⟩
  have formulas n (p : Formula n) (hp : p∈B.formulas n) (t : Fin n→D) :
      Request (fun S : State=>S.FormulaSolved p t) :=
    Request.at_nonempty_tuple (fun s S=>S.FormulaSolved p s) names (hFormula n p hp) t
  have atoms k l (t : Fin k→D) : Request (fun S : State=>S.OldAtomSolved k l t) :=
    Request.at_actual_tuple (fun s S=>S.OldAtomSolved k l s) names
      (fun S j=>S.serve_old_atom_at_semantic k l j (hAtomTrue S k l j) (hAtomFalse S k l j)
        (by simpa only [Formula.renameSlots,Function.comp_id] using hAtomTrueLegal S k l j)
        (by simpa only [Formula.renameSlots,Function.comp_id] using hAtomFalseLegal S k l j)) t
  have tests w (t : Fin (arity w)→D) : Request (fun S : State=>S.TestServed (suite w) t) :=
    Request.at_nonempty_tuple (fun s S=>S.TestServed (suite w) s) names (hTest w) t
  obtain ⟨I,hBase,hI,hSat⟩ := fair_same_carrier_model_of_semantic_read_bank A hPos B suite hRead hFalse hTypes
    names formulas atoms tests
  exact ⟨I,hBase,reads_closedSeed hStart hI,hSat⟩


end NamedCommitment
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.readings_keeps_stage_of_semantic_bank
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.fair_expansion_from_closed_seed_of_semantic_tests
