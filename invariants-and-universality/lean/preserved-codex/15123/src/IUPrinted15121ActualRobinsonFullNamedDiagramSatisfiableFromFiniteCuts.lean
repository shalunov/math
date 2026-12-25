import IUPrinted15121ActualExpandedLanguageAtomicDiagramAndReads
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Data.Finset.Union

/-! Every finite atomic cut of the same named Y diagram is satisfiable
together with the full actual elementary diagram of X. Compactness is
used exactly once, on the directed finite graph/disequality cuts. -/

open FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {X Y : Type u} [AlgebraOf σ X] [AlgebraOf σ Y]

abbrev ActualNamedDiagramCut (σ : Signature.{v}) (Y : Type u) :=
  Finset (ActualOriginalOpApplication σ Y) × Finset (ActualOriginalDistinctNames Y)

def actualDiagramCutSupport (d : ActualNamedDiagramCut σ Y) : Finset Y := by
  classical
  exact (d.1.biUnion fun q => Finset.univ.image q.2 ∪ {AlgebraOf.eval (σ:=σ) q.1 q.2}) ∪
    (d.2.biUnion fun p => {p.val.1,p.val.2})

private def supported_op_row (d : ActualNamedDiagramCut σ Y) (q : d.1) :
    SupportedNativeOperationRow σ (actualDiagramCutSupport d) := by
  classical
  exact
    { op := q.val.1
      input := fun i => ⟨q.val.2 i,by
        apply Finset.mem_union.mpr
        exact .inl (Finset.mem_biUnion.mpr
          ⟨q.val,q.property,Finset.mem_union.mpr
            (.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩)⟩
      output := ⟨AlgebraOf.eval (σ:=σ) q.val.1 q.val.2,by
        apply Finset.mem_union.mpr
        exact .inl (Finset.mem_biUnion.mpr ⟨q.val,q.property,Finset.mem_union.mpr (.inr (by simp))⟩)⟩ }

private def supported_neq_row (d : ActualNamedDiagramCut σ Y) (q : d.2) :
    actualDiagramCutSupport d × actualDiagramCutSupport d := by
  classical
  exact
    (⟨q.val.val.1,Finset.mem_union.mpr
      (.inr (Finset.mem_biUnion.mpr ⟨q.val,q.property,by simp⟩))⟩,
     ⟨q.val.val.2,Finset.mem_union.mpr
      (.inr (Finset.mem_biUnion.mpr ⟨q.val,q.property,by simp⟩))⟩)

def actualRobinsonDiagramCut (f : Hom σ X Y) (d : ActualNamedDiagramCut σ Y) :
    (σ.actualFirstOrderLanguage[[Y]]).Theory :=
  (σ.actualFirstOrderLanguage.lhomWithConstantsMap f.toFun).onTheory
      (σ.actualFirstOrderLanguage.elementaryDiagram X) ∪
    (actualOriginalOperationDiagramSentence '' (d.1 : Set (ActualOriginalOpApplication σ Y)) ∪
     actualOriginalDistinctDiagramSentence σ '' (d.2 : Set (ActualOriginalDistinctNames Y)))

def actualRobinsonDiagram (f : Hom σ X Y) : (σ.actualFirstOrderLanguage[[Y]]).Theory :=
  ⋃ d : ActualNamedDiagramCut σ Y, actualRobinsonDiagramCut f d

private theorem diagramCut_mono (f : Hom σ X Y) {d e : ActualNamedDiagramCut σ Y}
    (ho : d.1 ⊆ e.1) (hn : d.2 ⊆ e.2) :
    actualRobinsonDiagramCut f d ⊆ actualRobinsonDiagramCut f e :=
  Set.union_subset_union (fun _ h=>h) (Set.union_subset_union
    (Set.image_mono (fun _ h=>ho h)) (Set.image_mono (fun _ h=>hn h)))

/-- One actual X-structure with the new names read from z is sufficient for
the entire old elementary diagram and this selected finite atomic cut. -/
theorem actual_robinson_diagram_cut_satisfiable [Nonempty X]
    (f : Hom σ X Y) (hf : Function.Injective f.toFun)
    (reflect : ∀ n m (φ : ActualPrimitiveMatrix σ n m) (a : Fin n→X),
      φ.originalPrimitiveFormula.Realize (f.toFun ∘ a) → φ.originalPrimitiveFormula.Realize a)
    (d : ActualNamedDiagramCut σ Y) :
    (actualRobinsonDiagramCut f d).IsSatisfiable := by
  classical
  let L := σ.actualFirstOrderLanguage
  let S := actualDiagramCutSupport d
  let ops := d.1.attach.image (supported_op_row d)
  let neq := d.2.attach.image (supported_neq_row d)
  have hOps : ∀ q ∈ ops,q.Holds (Subtype.val : S→Y) := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hq
    rfl
  have hNeq : ∀ p ∈ neq,p.1 ≠ p.2 := by
    intro q hq heq
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hq
    exact p.val.property (congrArg (fun a : S => a.val) heq)
  obtain ⟨z,hOld,hO,hN⟩ := actual_finite_named_diagram_patch f hf reflect S ops neq hOps hNeq
  let _ : (FirstOrder.Language.constantsOn Y).Structure X :=
    FirstOrder.Language.constantsOn.structure z
  let _ : (L[[Y]]).Structure X := FirstOrder.Language.withConstantsStructure L Y
  have hExpand :
      (L.lhomWithConstantsMap f.toFun).IsExpansionOn X := by
    let _ : (FirstOrder.Language.constantsOn X).Structure X :=
      FirstOrder.Language.constantsOn.structure id
    let _ : (FirstOrder.Language.LHom.constantsOnMap f.toFun).IsExpansionOn X :=
      FirstOrder.Language.constantsOnMap_isExpansionOn (funext hOld)
    exact FirstOrder.Language.LHom.sumMap_isExpansionOn
      (FirstOrder.Language.LHom.id L) (FirstOrder.Language.LHom.constantsOnMap f.toFun) X
  let _ : (L.lhomWithConstantsMap f.toFun).IsExpansionOn X := hExpand
  let _ : X ⊨ actualRobinsonDiagramCut f d := by
    constructor
    intro φ hφ
    rcases hφ with (hφ | hφ | hφ)
    · obtain ⟨χ,hχ,rfl⟩ := hφ
      exact (FirstOrder.Language.LHom.realize_onSentence X
        (L.lhomWithConstantsMap f.toFun) χ).mpr hχ
    · obtain ⟨q,hq,rfl⟩ := hφ
      let q' : d.1 := ⟨q,hq⟩
      have hr : supported_op_row d q' ∈ ops :=
        Finset.mem_image.mpr ⟨q',by simp,rfl⟩
      exact (actualOriginalOperationDiagramSentence_read q).mpr (hO _ hr)
    · obtain ⟨q,hq,rfl⟩ := hφ
      let q' : d.2 := ⟨q,hq⟩
      have hr : supported_neq_row d q' ∈ neq :=
        Finset.mem_image.mpr ⟨q',by simp,rfl⟩
      exact (actualOriginalDistinctDiagramSentence_read q).mpr (hN _ hr)
  exact FirstOrder.Language.Theory.Model.isSatisfiable X

theorem actual_robinson_diagram_satisfiable [Nonempty X]
    (f : Hom σ X Y) (hf : Function.Injective f.toFun)
    (reflect : ∀ n m (φ : ActualPrimitiveMatrix σ n m) (a : Fin n→X),
      φ.originalPrimitiveFormula.Realize (f.toFun ∘ a) → φ.originalPrimitiveFormula.Realize a) :
    (actualRobinsonDiagram f).IsSatisfiable := by
  classical
  have hDir : Directed (· ⊆ ·) (actualRobinsonDiagramCut f) := by
    intro d e
    let c : ActualNamedDiagramCut σ Y := (d.1∪e.1,d.2∪e.2)
    exact ⟨c,
      diagramCut_mono f Finset.subset_union_left Finset.subset_union_left,
      diagramCut_mono f Finset.subset_union_right Finset.subset_union_right⟩
  let _ : Nonempty (ActualNamedDiagramCut σ Y) := ⟨(∅,∅)⟩
  exact (FirstOrder.Language.Theory.isSatisfiable_directed_union_iff hDir).mpr
    (fun d=>actual_robinson_diagram_cut_satisfiable f hf reflect d)

end
end InvariantsUniversality.ResidualDetector
