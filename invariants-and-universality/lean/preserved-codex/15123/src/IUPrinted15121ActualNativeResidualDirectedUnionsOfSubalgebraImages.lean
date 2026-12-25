import IUPrinted15121ActualFiniteResidualGraphDiagramCompactness
import Mathlib.Data.Finset.Union

namespace InvariantsUniversality.ResidualDetector

universe u v w

noncomputable section

variable {σ : Signature.{v}} {A G H : Type u}
variable [AlgebraOf σ A] [AlgebraOf σ G] [AlgebraOf σ H]

private theorem actualDirectedCover_finite {D : Type w} [Nonempty D] (U : D → Set G)
    (hDirected : Directed (· ⊆ ·) U) (hCover : ∀ g : G, ∃ i, g ∈ U i)
    (s : Finset G) : ∃ i, ∀ g ∈ s, g ∈ U i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Classical.choice ‹Nonempty D›, fun g hg => (Finset.notMem_empty g hg).elim⟩
  | insert g s _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := hCover g
    obtain ⟨k, hik, hjk⟩ := hDirected i j
    refine ⟨k, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hjk hj
    · exact hik (hi z hz)

private def actualDiagramMarks (s : Finset (ActualDiagramClause σ G)) : Finset G := by
  classical
  exact s.biUnion (fun q => insert (AlgebraOf.eval q.1 q.2) (Finset.univ.image q.2))

private theorem actualDiagramClause_input_mem_marks
    (s : Finset (ActualDiagramClause σ G)) (q : ActualDiagramClause σ G)
    (hq : q ∈ s) (k : Fin (σ.arity q.1)) :
    q.2 k ∈ actualDiagramMarks s := by
  classical
  exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)⟩

/-- Extend the chosen stage read only as a function for a finite diagram
test. There is no need for this read to be a homomorphism away from the
real stage; compactness supplies the global homomorphism afterward. -/
private def actualStageDiagramRead [Nonempty A] (e : Hom σ H G) (f : Hom σ H A) (x : G) : A := by
  classical
  exact if h : x ∈ Set.range e.toFun then f.toFun h.choose else Classical.choice ‹Nonempty A›

private theorem actualStageDiagramRead_on_image [Nonempty A] {e : Hom σ H G}
    (he : Function.Injective e.toFun) (f : Hom σ H A) (x : H) :
    actualStageDiagramRead e f (e.toFun x) = f.toFun x := by
  classical
  have hx : e.toFun x ∈ Set.range e.toFun := Set.mem_range_self x
  unfold actualStageDiagramRead
  rw [dite_eq_left hx]
  exact congrArg f.toFun (he hx.choose_spec)

private theorem actualStageDiagramRead_satisfies [Nonempty A] {e : Hom σ H G}
    (he : Function.Injective e.toFun) (f : Hom σ H A)
    (q : ActualDiagramClause σ G) (hInputs : ∀ k, q.2 k ∈ Set.range e.toFun) :
    SatisfiesActualDiagramClause q (actualStageDiagramRead e f) := by
  let a (k : Fin (σ.arity q.1)) : H := (hInputs k).choose
  have hA (k : Fin (σ.arity q.1)) : e.toFun (a k) = q.2 k := (hInputs k).choose_spec
  have hv : e.toFun (AlgebraOf.eval q.1 a) = AlgebraOf.eval q.1 q.2 :=
    (e.preserves q.1 a).trans (congrArg (AlgebraOf.eval (σ := σ) (A := G) q.1) (funext hA))
  change actualStageDiagramRead e f (AlgebraOf.eval q.1 q.2) =
    AlgebraOf.eval q.1 (actualStageDiagramRead e f ∘ q.2)
  rw [← hv, actualStageDiagramRead_on_image he f, f.preserves]
  apply congrArg (AlgebraOf.eval (σ := σ) (A := A) q.1)
  funext k
  change f.toFun (a k) = actualStageDiagramRead e f (q.2 k)
  rw [← hA k, actualStageDiagramRead_on_image he f]

/-- Native residual closure under a directed union of the actual images of
same-language algebra embeddings. The ambient operations themselves are
used, including nullaries. The separation clauses and the nonempty-power
condition are both retained, even for a singleton or empty ambient type. -/
theorem actualResidualOf_directed_union_of_images [Finite A] [Nonempty A]
    {D : Type w} [Nonempty D] (Stage : D → Type u) [∀ i, AlgebraOf σ (Stage i)]
    (e : ∀ i, Hom σ (Stage i) G) (he : ∀ i, Function.Injective (e i).toFun)
    (hDirected : Directed (· ⊆ ·) (fun i => Set.range (e i).toFun))
    (hCover : ∀ g : G, ∃ i, g ∈ Set.range (e i).toFun)
    (hResidual : ∀ i, IsResidualOf σ A (Stage i)) :
    IsResidualOf σ A G := by
  classical
  apply actual_residual_iff_finite_diagram_separation.mpr
  constructor
  · intro s
    obtain ⟨i, hi⟩ :=
      actualDirectedCover_finite (fun i => Set.range (e i).toFun) hDirected hCover
        (actualDiagramMarks s)
    obtain ⟨J, ⟨j⟩, F, _⟩ := hResidual i
    let f : Hom σ (Stage i) A := ⟨fun x => F.toFun x j, fun o a => congrFun (F.preserves o a) j⟩
    refine ⟨actualStageDiagramRead (e i) f, ?_⟩
    intro q hq
    exact actualStageDiagramRead_satisfies (he i) f q
      (fun k => hi (q.2 k) (actualDiagramClause_input_mem_marks s q hq k))
  · intro x y hxy s
    let marks := insert x (insert y (actualDiagramMarks s))
    obtain ⟨i, hi⟩ :=
      actualDirectedCover_finite (fun i => Set.range (e i).toFun) hDirected hCover marks
    obtain ⟨x₀, hx₀⟩ := hi x (Finset.mem_insert_self x _)
    obtain ⟨y₀, hy₀⟩ := hi y (Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
    have hn : x₀ ≠ y₀ := by
      intro h
      exact hxy (hx₀.symm.trans ((congrArg (e i).toFun h).trans hy₀))
    obtain ⟨J, _, F, hF⟩ := hResidual i
    have hJ : ∃ j : J, F.toFun x₀ j ≠ F.toFun y₀ j := by
      by_contra hz
      exact hn (hF (funext (fun j => Classical.byContradiction (fun h => hz ⟨j, h⟩))))
    obtain ⟨j, hj⟩ := hJ
    let f : Hom σ (Stage i) A := ⟨fun g => F.toFun g j, fun o a => congrFun (F.preserves o a) j⟩
    refine ⟨actualStageDiagramRead (e i) f, ?_, ?_⟩
    · rw [← hx₀, ← hy₀, actualStageDiagramRead_on_image (he i) f,
        actualStageDiagramRead_on_image (he i) f]
      exact hj
    · intro q hq
      exact actualStageDiagramRead_satisfies (he i) f q (fun k =>
        hi (q.2 k) (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (actualDiagramClause_input_mem_marks s q hq k))))

#print axioms actualResidualOf_directed_union_of_images

end
end InvariantsUniversality.ResidualDetector
