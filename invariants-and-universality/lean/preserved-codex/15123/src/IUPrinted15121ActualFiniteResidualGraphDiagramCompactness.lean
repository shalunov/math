import IUPrinted15121ActualResidualOrdinaryHostCosts
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Finset.Image

open Set

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {G A : Type u} [AlgebraOf σ G] [AlgebraOf σ A]

/-- An actual multiplication/operation-table equation from the
diagram of G, with no changed symbol or enlarged signature. -/
def ActualDiagramClause (σ : Signature.{v}) (G : Type u) := Σ o : σ.Op, Fin (σ.arity o) → G

def SatisfiesActualDiagramClause (q : ActualDiagramClause σ G) (f : G → A) : Prop :=
  f (AlgebraOf.eval q.1 q.2) = AlgebraOf.eval q.1 (f ∘ q.2)

private theorem actualDiagramClause_closed [TopologicalSpace A] [DiscreteTopology A]
    (q : ActualDiagramClause σ G) : IsClosed {f : G → A | SatisfiesActualDiagramClause q f} := by
  have hl : Continuous (fun f : G → A => f (AlgebraOf.eval q.1 q.2)) := continuous_apply _
  have hh : Continuous (fun a : Fin (σ.arity q.1) → A => AlgebraOf.eval q.1 a) :=
    continuous_of_discreteTopology
  have hr : Continuous (fun f : G → A => f ∘ q.2) :=
    continuous_pi (fun i => continuous_apply (q.2 i))
  exact isClosed_eq hl (hh.comp hr)

theorem actualHomWithOptionalCondition [Finite A]
    (P : (G → A) → Prop)
    (hP : let _ : TopologicalSpace A := ⊥; IsClosed {f : G → A | P f})
    (h : ∀ s : Finset (ActualDiagramClause σ G), ∃ f : G → A,
      P f ∧ ∀ q ∈ s, SatisfiesActualDiagramClause q f) :
    ∃ h : Hom σ G A, P h.toFun := by
  classical
  let _ : TopologicalSpace A := ⊥
  let _ : DiscreteTopology A := ⟨rfl⟩
  let E : Option (ActualDiagramClause σ G) → Set (G → A)
    | none => {f | P f}
    | some q => {f | SatisfiesActualDiagramClause q f}
  have hE : ∀ i, IsClosed (E i) := by
    intro i
    cases i with
    | none => exact hP
    | some q => exact actualDiagramClause_closed q
  have hfin (s : Finset (Option (ActualDiagramClause σ G))) : (⋂ i ∈ s, E i).Nonempty := by
    have hinj (a a' : Option (ActualDiagramClause σ G)) (b : ActualDiagramClause σ G)
        (ha : b ∈ id a) (ha' : b ∈ id a') : a = a' :=
      (Option.mem_def.1 ha).trans (Option.mem_def.1 ha').symm
    let t := s.filterMap id hinj
    obtain ⟨f,hf,hq⟩ := h t
    refine ⟨f,Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun hi => ?_⟩
    cases i with
    | none => exact hf
    | some q => exact hq q ((Finset.mem_filterMap id).2 ⟨some q,hi,rfl⟩)
  obtain ⟨f,hf⟩ := CompactSpace.iInter_nonempty hE hfin
  exact ⟨⟨f,fun o a => Set.mem_iInter.1 hf (some ⟨o,a⟩)⟩,Set.mem_iInter.1 hf none⟩

/-- Global A-homomorphisms and separation follow from genuinely
finite pieces of the original algebra diagram. The same finite A,
not a reduced product or a larger ambient algebra, is used. -/
theorem actualHom_of_finite_graph_clauses [Finite A]
    (h : ∀ s : Finset (ActualDiagramClause σ G), ∃ f : G → A,
      ∀ q ∈ s, SatisfiesActualDiagramClause q f) : Nonempty (Hom σ G A) :=
  ⟨(actualHomWithOptionalCondition (fun _ => True) (by let _ : TopologicalSpace A := ⊥; exact isClosed_univ)
    (fun s => let ⟨f,hf⟩ := h s; ⟨f,trivial,hf⟩)).choose⟩

theorem actualSeparatingHom_of_finite_graph_clauses [Finite A] (x y : G)
    (h : ∀ s : Finset (ActualDiagramClause σ G), ∃ f : G → A,
      f x ≠ f y ∧ ∀ q ∈ s, SatisfiesActualDiagramClause q f) :
    ∃ h : Hom σ G A, h.toFun x ≠ h.toFun y := by
  apply actualHomWithOptionalCondition (fun f => f x ≠ f y) _ h
  let _ : TopologicalSpace A := ⊥
  let _ : DiscreteTopology A := ⟨rfl⟩
  have hxy : Continuous (fun f : G → A => (f x,f y)) :=
    (continuous_apply x).prodMk (continuous_apply y)
  exact (isClosed_discrete {p : A × A | p.1 ≠ p.2}).preimage hxy

/-- The exact nonempty-power residual convention is equivalent to
finite satisfiability of the diagram, with each distinct named pair
separable in the same finite test algebra. The first conjunct is
independent of the second, even for singleton G. -/
theorem actual_residual_iff_finite_diagram_separation [Finite A] :
    IsResidualOf σ A G ↔
      (∀ s : Finset (ActualDiagramClause σ G), ∃ f : G → A,
        ∀ q ∈ s, SatisfiesActualDiagramClause q f) ∧
      (∀ x y : G, x ≠ y → ∀ s : Finset (ActualDiagramClause σ G), ∃ f : G → A,
        f x ≠ f y ∧ ∀ q ∈ s, SatisfiesActualDiagramClause q f) := by
  classical
  constructor
  · rintro ⟨I,⟨i⟩,e,he⟩
    have hPoint (j : I) (q : ActualDiagramClause σ G) :
        SatisfiesActualDiagramClause q (fun x => e.toFun x j) :=
      congrFun (e.preserves q.1 q.2) j
    refine ⟨fun s => ⟨fun x => e.toFun x i,fun q _ => hPoint i q⟩,?_⟩
    intro x y hxy s
    have hj : ∃ j, e.toFun x j ≠ e.toFun y j := by
      by_contra hn
      exact hxy (he (funext (fun j => Classical.byContradiction (fun h => hn ⟨j,h⟩))))
    obtain ⟨j,hj⟩ := hj
    exact ⟨fun a => e.toFun a j,hj,fun q _ => hPoint j q⟩
  · rintro ⟨hAll,hSep⟩
    let I := Hom σ G A
    let eval : Hom σ G (I → A) :=
      ⟨fun x i => i.toFun x,fun o a => funext (fun i => i.preserves o a)⟩
    refine ⟨I,actualHom_of_finite_graph_clauses hAll,eval,?_⟩
    intro x y he
    by_contra hne
    obtain ⟨i,hi⟩ := actualSeparatingHom_of_finite_graph_clauses x y (hSep x y hne)
    exact hi (congrFun he i)

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actual_residual_iff_finite_diagram_separation
