import IUPrintedErasurePrefixReadsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Ordinal Function MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {b : Ordinal.{u}}

def saturatedRaw (x : RawPlacementPresentation b) : RawPlacementPresentation b :=
  fun r i P=>decide (normalizedMember x r i P)

theorem saturatedRaw_letterEq (x : RawPlacementPresentation b) (r : Rank b) :
    ∀ i,placementLetterEq (saturatedRaw x) x r i i := by
  induction r using (placementRankWF b).induction with
  | h r ih =>
    intro i
    rw [placementLetterEq_unfold]
    constructor
    · intro P hP
      obtain ⟨Q,hQ,hM⟩ := of_decide_eq_true hP
      refine ⟨Q,hQ,hM.1,hM.2.imp ?_⟩
      intro p q h
      exact ⟨h.1,letterEq_trans _ _ _ _ _ _ _ (ih p.1.1 p.1.2 p.2) h.2⟩
    · intro Q hQ
      refine ⟨Q,decide_eq_true ⟨Q,hQ,?_⟩,recordMatch_refl (fun p=>ih p.1 p.2) Q⟩
      exact recordMatch_refl (fun p=>letterEq_refl x p.1) Q

theorem saturatedRaw_letterEq_both (x y : RawPlacementPresentation b) (r : Rank b) (i j : ℕ) :
    placementLetterEq (saturatedRaw x) (saturatedRaw y) r i j ↔ placementLetterEq x y r i j := by
  refine ⟨fun h=>?_,fun h=>?_⟩
  · exact letterEq_trans _ _ _ _ _ _ _
      (letterEq_trans _ _ _ _ _ _ _ (letterEq_flip _ _ _ _ _ (saturatedRaw_letterEq x r i)) h)
      (saturatedRaw_letterEq y r j)
  · exact letterEq_trans _ _ _ _ _ _ _
      (letterEq_trans _ _ _ _ _ _ _ (saturatedRaw_letterEq x r i) h)
      (letterEq_flip _ _ _ _ _ (saturatedRaw_letterEq y r j))

theorem saturatedRaw_prefix (x : RawPlacementPresentation b) (r : Rank b) :
    isPrefixRoster (cutRaw r (saturatedRaw x)) x := by
  intro q
  have h i : placementLetterEq (padRaw r (cutRaw r (saturatedRaw x))) x q.1 i i :=
    letterEq_trans _ _ _ _ _ _ _ (letterEq_cut_pad (saturatedRaw x) q i)
      (saturatedRaw_letterEq x q.1 i)
  exact ⟨fun i=>⟨i,h i⟩,fun i=>⟨i,letterEq_flip _ _ _ _ _ (h i)⟩⟩

theorem saturatedRaw_measurable [Countable (Rank b)] :
    Measurable (@saturatedRaw b) := by
  refine Measurable.of_eval (fun r=>Measurable.of_eval (fun i=>Measurable.of_eval fun P=>?_))
  have eq : (fun x=>saturatedRaw x r i P) =
      {x | normalizedMember x r i P}.piecewise (fun _=>true) (fun _=>false) := by
    funext x
    by_cases h : normalizedMember x r i P <;> simp [saturatedRaw,Set.piecewise,h]
  rw [eq]
  exact Measurable.piecewise (normalizedMember_measurable measurable_id _ _ _) measurable_const measurable_const

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.saturatedRaw_prefix
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.saturatedRaw_measurable
