import IUPrinted15121ActualFiniteResidualGraphDiagramCompactness
import IUPrinted15121ActualFinitaryAlgebraFirstOrderLanguageAndStoneTermRead
import Mathlib.Data.Finset.Union

open Set FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}}

structure ActualGraphAtom (σ : Signature.{v}) (V : Type u) where
  op : σ.Op
  input : Fin (σ.arity op) → V
  output : V

structure ActualGraphHorn (σ : Signature.{v}) where
  Vars : Type u
  Premises : Type (max u v)
  [finiteVars : Finite Vars]
  [finitePremises : Finite Premises]
  atom : Premises → ActualGraphAtom σ Vars
  conclusion : Option (Vars × Vars)

attribute [instance] ActualGraphHorn.finiteVars ActualGraphHorn.finitePremises

namespace ActualGraphHorn
variable (k : ActualGraphHorn.{u,v} σ) {A : Type u} [AlgebraOf σ A]

def conclusionHolds (x : k.Vars → A) : Prop :=
  match k.conclusion with
  | none => False
  | some p => x p.1 = x p.2

def holds (A : Type u) [AlgebraOf σ A] : Prop :=
  ∀ x : k.Vars → A, (∀ j, AlgebraOf.eval (k.atom j).op (x ∘ (k.atom j).input) = x (k.atom j).output) →
    k.conclusionHolds x

def clauseFormula (j : k.Premises) : σ.actualFirstOrderLanguage.Formula (Empty ⊕ k.Vars) :=
  let a := k.atom j
  let t : σ.actualFirstOrderLanguage.Term (Empty ⊕ k.Vars) :=
    FirstOrder.Language.Term.func ⟨a.op,rfl⟩ (fun i => .var (.inr (a.input i)))
  t.equal (.var (.inr a.output))

def conclusionFormula : σ.actualFirstOrderLanguage.Formula (Empty ⊕ k.Vars) :=
  match k.conclusion with
  | none => ⊥
  | some p => (FirstOrder.Language.Term.var (Sum.inr p.1)).equal (.var (.inr p.2))

/-- The exact original operation table in universal Horn form,
permitting a literal false conclusion as in the printed convention. -/
def sentence : σ.actualFirstOrderLanguage.Sentence :=
  Language.Formula.iAlls k.Vars ((Language.Formula.iInf k.clauseFormula).imp k.conclusionFormula)

theorem realize_iff : A ⊨ k.sentence ↔ k.holds A := by
  change Language.Formula.Realize k.sentence (default : Empty → A) ↔ _
  rw [sentence,Language.Formula.realize_iAlls]
  unfold holds
  apply forall_congr'
  intro x
  rw [Language.Formula.realize_imp,Language.Formula.realize_iInf]
  have hats (j : k.Premises) :
      (k.clauseFormula j).Realize (Sum.elim (default : Empty → A) x) ↔
        AlgebraOf.eval (k.atom j).op (x ∘ (k.atom j).input) = x (k.atom j).output := by
    rfl
  have hc : k.conclusionFormula.Realize (Sum.elim (default : Empty → A) x) ↔ k.conclusionHolds x := by
    cases h : k.conclusion <;> rw [conclusionFormula,conclusionHolds,h] <;> exact Iff.rfl
  exact imp_congr (forall_congr' hats) hc

end ActualGraphHorn

/-- Only original Horn sentences true in the single finite generator. -/
def actualResidualHornTheory (σ : Signature.{v}) (A : Type u) [AlgebraOf σ A] :
    σ.actualFirstOrderLanguage.Theory :=
  {s | ∃ k : ActualGraphHorn.{u,v} σ, k.holds A ∧ s = k.sentence}

variable {G A : Type u} [AlgebraOf σ G] [AlgebraOf σ A]

theorem residual_models_actual_horn (h : IsResidualOf σ A G) :
    G ⊨ actualResidualHornTheory σ A := by
  rw [FirstOrder.Language.Theory.model_iff_subset_completeTheory]
  rintro φ ⟨k,hk,rfl⟩
  apply FirstOrder.Language.mem_completeTheory.2
  apply (k.realize_iff (A := G)).2
  intro x hx
  obtain ⟨I,⟨i⟩,e,he⟩ := h
  have hp (l : I) (j : k.Premises) :
      AlgebraOf.eval (k.atom j).op ((fun g => e.toFun g l) ∘ x ∘ (k.atom j).input) =
        e.toFun (x (k.atom j).output) l := by
    have hg := congrFun (e.preserves (k.atom j).op (x ∘ (k.atom j).input)) l
    change e.toFun (AlgebraOf.eval (k.atom j).op (x ∘ (k.atom j).input)) l = _ at hg
    rw [hx j] at hg
    exact hg.symm
  have hA (l : I) := hk (fun z => e.toFun (x z) l) (hp l)
  unfold ActualGraphHorn.conclusionHolds
  cases hc : k.conclusion with
  | none => simpa only [ActualGraphHorn.conclusionHolds,hc] using hA i
  | some p =>
    apply he
    funext l
    simpa only [ActualGraphHorn.conclusionHolds,hc] using hA l

private def marks (s : Finset (ActualDiagramClause σ G)) (r : Option (G × G)) : Finset G := by
  classical
  exact s.biUnion (fun q => insert (AlgebraOf.eval q.1 q.2) (Finset.univ.image q.2)) ∪
    r.elim ∅ (fun p => {p.1,p.2})

private theorem out_mem_marks {s : Finset (ActualDiagramClause σ G)} {r : Option (G × G)}
    {q : ActualDiagramClause σ G} (hq : q ∈ s) :
    AlgebraOf.eval q.1 q.2 ∈ marks s r := by
  classical
  exact Finset.mem_union.2 (Or.inl (Finset.mem_biUnion.2 ⟨q,hq,Finset.mem_insert_self _ _⟩))

private theorem in_mem_marks {s : Finset (ActualDiagramClause σ G)} {r : Option (G × G)}
    {q : ActualDiagramClause σ G} (hq : q ∈ s) (j : Fin (σ.arity q.1)) :
    q.2 j ∈ marks s r := by
  classical
  exact Finset.mem_union.2 (Or.inl (Finset.mem_biUnion.2
    ⟨q,hq,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩))

private theorem first_mem_marks (s : Finset (ActualDiagramClause σ G)) (a b : G) :
    a ∈ marks s (some (a,b)) := by
  classical
  exact Finset.mem_union.2 (Or.inr (Finset.mem_insert_self _ _))

private theorem second_mem_marks (s : Finset (ActualDiagramClause σ G)) (a b : G) :
    b ∈ marks s (some (a,b)) := by
  classical
  exact Finset.mem_union.2 (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

private def compiled (s : Finset (ActualDiagramClause σ G)) (r : Option (G × G)) :
    ActualGraphHorn.{u,v} σ where
  Vars := marks s r
  Premises := s
  finiteVars := inferInstance
  finitePremises := inferInstance
  atom q := ⟨q.val.1,fun i => ⟨q.val.2 i,in_mem_marks q.property i⟩,
    ⟨AlgebraOf.eval q.val.1 q.val.2,out_mem_marks q.property⟩⟩
  conclusion := match r with
    | none => none
    | some (a,b) => some (⟨a,first_mem_marks s a b⟩,⟨b,second_mem_marks s a b⟩)

private def extendMarks [Nonempty A] {s : Finset (ActualDiagramClause σ G)} {r : Option (G × G)}
    (x : (compiled s r).Vars → A) (g : G) : A := by
  classical
  exact if h : g ∈ marks s r then x ⟨g,h⟩ else Classical.choice ‹Nonempty A›

private theorem extendMarks_at [Nonempty A] {s : Finset (ActualDiagramClause σ G)}
    {r : Option (G × G)} (x : (compiled s r).Vars → A) {g : G} (h : g ∈ marks s r) :
    extendMarks x g = x ⟨g,h⟩ := by
  classical
  exact dite_eq_left h

private theorem extendMarks_actual_clauses [Nonempty A]
    {s : Finset (ActualDiagramClause σ G)} {r : Option (G × G)}
    (x : (compiled s r).Vars → A)
    (h : ∀ j, AlgebraOf.eval ((compiled s r).atom j).op (x ∘ ((compiled s r).atom j).input) =
      x ((compiled s r).atom j).output) :
    ∀ q ∈ s, SatisfiesActualDiagramClause q (extendMarks x) := by
  intro q hq
  have hh := h ⟨q,hq⟩
  change extendMarks x (AlgebraOf.eval q.1 q.2) = AlgebraOf.eval q.1 (extendMarks x ∘ q.2)
  rw [extendMarks_at x (out_mem_marks hq)]
  exact hh.symm.trans (congrArg (AlgebraOf.eval (σ := σ) (A := A) q.1)
    (funext (fun i => (extendMarks_at x (in_mem_marks hq i)).symm)))

private theorem compiled_holds_in_G_premises (s : Finset (ActualDiagramClause σ G))
    (r : Option (G × G)) (q : (compiled s r).Premises) :
    AlgebraOf.eval ((compiled s r).atom q).op (Subtype.val ∘ ((compiled s r).atom q).input) =
      ((compiled s r).atom q).output.val := rfl

theorem models_actual_horn_implies_residual [Finite A] [Nonempty A]
    (h : G ⊨ actualResidualHornTheory σ A) : IsResidualOf σ A G := by
  classical
  apply actual_residual_iff_finite_diagram_separation.2
  have hHorn (k : ActualGraphHorn.{u,v} σ) (hk : k.holds A) : k.holds G :=
    (k.realize_iff (A := G)).1 (h.realize_of_mem k.sentence
      (show k.sentence ∈ actualResidualHornTheory σ A from ⟨k,hk,rfl⟩))
  constructor
  · intro s
    by_contra impossible
    have hs : (compiled s none).holds A := by
      intro x hx
      exact impossible ⟨extendMarks x,extendMarks_actual_clauses x hx⟩
    exact hHorn (compiled s none) hs Subtype.val (compiled_holds_in_G_premises s none)
  · intro a b hne s
    by_contra impossible
    have hs : (compiled s (some (a,b))).holds A := by
      intro x hx
      by_contra hxy
      have hc : extendMarks x a ≠ extendMarks x b := by
        rw [extendMarks_at x (first_mem_marks s a b),extendMarks_at x (second_mem_marks s a b)]
        exact hxy
      exact impossible ⟨extendMarks x,hc,extendMarks_actual_clauses x hx⟩
    exact hne (hHorn (compiled s (some (a,b))) hs Subtype.val (compiled_holds_in_G_premises s _))

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.residual_models_actual_horn
#print axioms InvariantsUniversality.ResidualDetector.models_actual_horn_implies_residual
