import IUPrinted15123ActualNativeUniversalHornResidualModelRoundtrip
import IUPrinted15121ActualPrimitiveMatrixTransportAndResidualJointEmbedding
import IUPrinted15121ActualPrimitiveAndExistentialBlockerFormulasInOriginalLanguage
import IUPrinted15121ActualCompactnessSameUniverseWithOriginalNamedConstants

open Set FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {A G H : Type u}
  [AlgebraOf σ A] [AlgebraOf σ G] [AlgebraOf σ H]

/-- A requested literal primitive formula and its old parameter tuple. -/
structure ActualPrimitiveDemand (σ : Signature.{v}) (G : Type u) where
  n : ℕ
  m : ℕ
  matrix : ActualPrimitiveMatrix σ n m
  a : Fin n → G

namespace ActualPrimitiveDemand

def realizedAlong (q : ActualPrimitiveDemand σ G) (j : Hom σ G H) : Prop :=
  ∃ b : Fin q.m → H, q.matrix.realizesAt (j.toFun ∘ q.a) b

theorem realizedAlong_comp (q : ActualPrimitiveDemand σ G) (j : Hom σ G H)
    {K : Type u} [AlgebraOf σ K] (f : Hom σ H K)
    (hf : Function.Injective f.toFun) (h : q.realizedAlong j) :
    q.realizedAlong (BooleanPower.compose f j) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨f.toFun ∘ b, (q.matrix.realizesAt_iff_of_injective_hom f hf _ _).2 hb⟩

end ActualPrimitiveDemand

def ActualJointPrimitiveExtension (S : Set (ActualPrimitiveDemand σ G)) : Prop :=
  ∃ (H : Type u) (iH : AlgebraOf σ H),
    let _ : AlgebraOf σ H := iH
    IsResidualOf σ A H ∧ ∃ j : Hom σ G H, Function.Injective j.toFun ∧
      ∀ q ∈ S, q.realizedAlong j

namespace ActualNamedPrimitiveDiagram

local notation "𝕃" => σ.actualFirstOrderLanguage

def graph (q : ActualDiagramClause σ G) : (𝕃).Formula G :=
  Language.Term.equal (.func ⟨q.1,rfl⟩ (fun i => .var (q.2 i)))
    (.var (AlgebraOf.eval (σ := σ) q.1 q.2))

def unequal (x y : G) : (𝕃).Formula G :=
  (Language.Term.equal (.var x) (.var y)).not

def demand (q : ActualPrimitiveDemand σ G) : (𝕃).Formula G :=
  q.matrix.originalPrimitiveFormula.relabel q.a

def base (σ : Signature.{v}) (A G : Type u) [AlgebraOf σ A] [AlgebraOf σ G] :
    σ.actualFirstOrderLanguage[[G]].Theory :=
  (σ.actualFirstOrderLanguage.lhomWithConstants G).onTheory (actualResidualHornTheory σ A) ∪
    (Set.range (fun q : ActualDiagramClause σ G => Language.Formula.equivSentence (graph q)) ∪
      {τ | ∃ x y : G, x ≠ y ∧ τ = Language.Formula.equivSentence (unequal x y)})

def theory (S : Set (ActualPrimitiveDemand σ G)) : 𝕃[[G]].Theory :=
  base σ A G ∪ (fun q => Language.Formula.equivSentence (demand q)) '' S

theorem graph_realize (q : ActualDiagramClause σ G) (f : G → H) :
    (graph q).Realize f ↔
      AlgebraOf.eval (σ := σ) q.1 (f ∘ q.2) = f (AlgebraOf.eval (σ := σ) q.1 q.2) := by
  rw [graph, Language.Formula.realize_equal]
  change AlgebraOf.eval (σ := σ) q.1 (fun i => f (q.2 (Fin.cast rfl i))) =
    f (AlgebraOf.eval (σ := σ) q.1 q.2) ↔ _
  simp only [Fin.cast_eq_self, Function.comp_def]

theorem unequal_realize (x y : G) (f : G → H) :
    (unequal (σ := σ) x y).Realize f ↔ f x ≠ f y := by
  simp only [unequal, Language.Formula.realize_not, Language.Formula.realize_equal,
    Language.Term.realize_var]

theorem demand_realize (q : ActualPrimitiveDemand σ G) (f : G → H) :
    (demand q).Realize f ↔ ∃ b : Fin q.m → H, q.matrix.realizesAt (f ∘ q.a) b := by
  rw [demand, Language.Formula.realize_relabel]
  exact q.matrix.originalPrimitiveFormula_realize_iff _

theorem satisfiable_of_extension [Nonempty G] {S : Set (ActualPrimitiveDemand σ G)}
    (h : ActualJointPrimitiveExtension (A := A) S) :
    (theory (A := A) S).IsSatisfiable := by
  obtain ⟨K,iK,hK,j,hj,hAll⟩ := h
  let _ : AlgebraOf σ K := iK
  let _ : Nonempty K := Nonempty.map j.toFun inferInstance
  let _ : (Language.constantsOn G).Structure K := Language.constantsOn.structure j.toFun
  let _ : 𝕃[[G]].Structure K := Language.withConstantsStructure 𝕃 G
  have hHorn : K ⊨ ((𝕃).lhomWithConstants G).onTheory (actualResidualHornTheory σ A) :=
    (Language.LHom.onTheory_model _ _).2 (residual_models_actual_horn hK)
  have hModel : K ⊨ theory (A := A) S := by
    refine ⟨fun τ hτ => ?_⟩
    rcases hτ with (hτ | hτ) | hτ
    · exact hHorn.realize_of_mem _ hτ
    · rcases hτ with ⟨q,rfl⟩ | ⟨x,y,hne,rfl⟩
      · exact (Language.Formula.realize_equivSentence K (graph q)).2
          ((graph_realize q j.toFun).2 (j.preserves q.1 q.2).symm)
      · exact (Language.Formula.realize_equivSentence K (unequal (σ := σ) x y)).2
          ((unequal_realize x y j.toFun).2 (fun he => hne (hj he)))
    · obtain ⟨q,hq,rfl⟩ := hτ
      exact (Language.Formula.realize_equivSentence K (demand q)).2
        ((demand_realize q j.toFun).2 (hAll q hq))
  exact Language.Theory.Model.isSatisfiable K

theorem extension_of_satisfiable [Finite σ.Op] [Finite A] [Nonempty A]
    {S : Set (ActualPrimitiveDemand σ G)} (h : (theory (A := A) S).IsSatisfiable) :
    ActualJointPrimitiveExtension (A := A) S := by
  let _ : Small.{u} 𝕃[[G]].Symbols := actualFiniteSignature_symbolsWithNames_small σ G
  have hMsmall : Nonempty (Language.Theory.ModelType.{max v u,0,u} (theory (A := A) S)) :=
    actual_satisfiable_has_model_in_small_symbol_universe h
  obtain ⟨M⟩ := hMsmall
  let r : (𝕃).Structure M := ((𝕃).lhomWithConstants G).reduct M
  let _ : (𝕃).Structure M := r
  let _ : ((𝕃).lhomWithConstants G).IsExpansionOn M := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  let iM : AlgebraOf σ M := actualAlgebraOfFirstOrderStructure r
  let _ : AlgebraOf σ M := iM
  let e (x : G) : M := ((𝕃).con x : M)
  have hFormula (φ : (𝕃).Formula G) (hφ : Language.Formula.equivSentence φ ∈ theory (A := A) S) :
      @Language.Formula.Realize 𝕃 M (@actualFirstOrderStructure σ M iM) G φ e := by
    rw [actualFirstOrderStructure_roundtrip r]
    exact (Language.Formula.realize_equivSentence M φ).1 (M.is_model.realize_of_mem _ hφ)
  have hM0 : M ⊨ ((𝕃).lhomWithConstants G).onTheory (actualResidualHornTheory σ A) :=
    ⟨fun τ ht => M.is_model.realize_of_mem _ (Or.inl (Or.inl ht))⟩
  have hM : IsResidualOf σ A M :=
    (actualOriginalHornModel_iff_nativeResidual (A := A) r).1
      ((Language.LHom.onTheory_model _ _).1 hM0)
  let j : Hom σ G M :=
    ⟨e, fun o a => by
      let q : ActualDiagramClause σ G := ⟨o,a⟩
      exact ((graph_realize q e).1 (hFormula (graph q)
        (Or.inl (Or.inr (Or.inl ⟨q,rfl⟩))))).symm⟩
  refine ⟨M,iM,hM,j,?_,?_⟩
  · intro x y hxy
    by_contra hn
    exact (unequal_realize x y e).1 (hFormula (unequal (σ := σ) x y)
      (Or.inl (Or.inr (Or.inr ⟨x,y,hn,rfl⟩)))) hxy
  · intro q hq
    exact (demand_realize q e).1 (hFormula (demand q) (Or.inr ⟨q,hq,rfl⟩))

end ActualNamedPrimitiveDiagram

/-- Joint compatibility is compact. This does not assert that separately
realizable requests are jointly realizable. Finite subfamilies have to
be realized over the one designated copy of the old G. -/
theorem actualJointPrimitiveExtension_of_finite [Finite σ.Op] [Finite A] [Nonempty A]
    [Nonempty G] {S : Set (ActualPrimitiveDemand σ G)}
    (h : ∀ F : Set (ActualPrimitiveDemand σ G), F.Finite → F ⊆ S →
      ActualJointPrimitiveExtension (A := A) F) :
    ActualJointPrimitiveExtension (A := A) S := by
  classical
  let U (s : Finset S) := ActualNamedPrimitiveDiagram.theory (A := A) (Subtype.val '' (s : Set S))
  have hDirected : Directed (· ⊆ ·) U := by
    intro x y
    refine ⟨x ∪ y,?_,?_⟩
    · exact Set.union_subset_union_right _
        (Set.image_mono (Set.image_mono (show (x : Set S) ⊆ (↑(x ∪ y) : Set S) from
          fun _ hx => Finset.mem_union_left _ hx)))
    · exact Set.union_subset_union_right _
        (Set.image_mono (Set.image_mono (show (y : Set S) ⊆ (↑(x ∪ y) : Set S) from
          fun _ hy => Finset.mem_union_right _ hy)))
  have hU s : (U s).IsSatisfiable :=
    ActualNamedPrimitiveDiagram.satisfiable_of_extension (h _ (s.finite_toSet.image _)
      (fun _ ⟨q,_,he⟩ => he ▸ q.property))
  have hEq : ActualNamedPrimitiveDiagram.theory (A := A) S = ⋃ s, U s := by
    ext τ
    constructor
    · rintro (hτ | ⟨q,hq,rfl⟩)
      · exact Set.mem_iUnion.2 ⟨∅,Or.inl hτ⟩
      · exact Set.mem_iUnion.2 ⟨{⟨q,hq⟩},Or.inr ⟨q,⟨⟨q,hq⟩,by simp,rfl⟩,rfl⟩⟩
    · intro hτ
      obtain ⟨s,hτ⟩ := Set.mem_iUnion.1 hτ
      rcases hτ with hτ | ⟨q,⟨q',_,rfl⟩,rfl⟩
      · exact Or.inl hτ
      · exact Or.inr ⟨q',q'.property,rfl⟩
  apply ActualNamedPrimitiveDiagram.extension_of_satisfiable
  rw [hEq]
  exact (Language.Theory.isSatisfiable_directed_union_iff hDirected).2 hU

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actualJointPrimitiveExtension_of_finite
