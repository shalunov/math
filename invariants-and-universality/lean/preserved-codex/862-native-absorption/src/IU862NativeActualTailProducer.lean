import IU862NativeTailProductBank

/-! The only remaining local analytic donor for §8.6.1 is positivity
of next-row sections for a closed positive section, on the actual
same-model shifted product law. This file supplies the other
analytic-to-prefix components with no theorem-shaped projection. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 7000

def TailPositiveExtensions (M : Model.{u}) (laws W : M.obj) :=
  ∀ K, M.mem K (ActualBorel M) → ModelOpen M (ClopenDiff M (IU882.C M) K) →
    ∀ n : N M, ∀ r, M.mem r (RawSpace M n.v) →
      PositiveCut M (read M (read M (TailMeasureBank M laws) n.v) (Section M n r (RowsOfTapeEvent M K))) →
      Big M (read M W n.v) (fun d => ∃ x : Real M, degree x = d ∧
        PositiveCut M (read M (read M (TailMeasureBank M laws) (S n).v)
          (Section M (S n) (Append M n r x.v) (RowsOfTapeEvent M K))))

theorem raw_local_full_of_tail_extensions {laws W K : M.obj}
    (extension : TailPositiveExtensions M laws W)
    (k : M.mem K (ActualBorel M)) (closed : ModelOpen M (ClopenDiff M (IU882.C M) K))
    (weights : ∀ n : N M, Ultra M (Deg M) (read M W n.v)) (n : N M) :
    RawLocalFull M (PositivePrefixBank M (RowsOfTapeEvent M K) (TailMeasureBank M laws)) (read M W n.v) n := by
  intro p _ r good
  have mem := good.2
  rw [positivePrefixBank_read,positivePrefix_spec] at mem
  have h := extension K k closed n r mem.1 mem.2
  apply (weights n).mono h
  rintro d _ ⟨x,xd,H⟩
  have xC : M.mem x.v (IU882.C M) := (C_spec _).mpr ⟨x,rfl⟩
  have xd' : degree (view M x.v) = d := by simpa only [view_eq] using xd
  have e := append_represents good.1 xC xd'
  refine ⟨Append M n r x.v,⟨e,?_⟩,restrict_raw_append good.1.1⟩
  rw [positivePrefixBank_read,positivePrefix_spec]
  exact ⟨(rawSpace_spec _ _).mpr e.1,H⟩

theorem compact_producer_of_actual_tail_extensions {Borel laws W : M.obj}
    (μ : CodedRowProbabilities M Borel laws) (ad : AD M) (cancel : BoundedCutCancel M)
    (weights : ∀ n : N M, Ultra M (Deg M) (read M W n.v))
    (extension : TailPositiveExtensions M laws W) :
    CompactTestProducer M laws W := by
  intro E sub ne
  obtain ⟨z,hz⟩ := Classical.byContradiction (p:=∃ z, M.mem z (OuterCandidate M (ProductClopen M laws) E))
    (fun k => ne (M.ext _ _ (fun x => ⟨fun h => (k ⟨x,h⟩).elim,fun h => (M.empty_spec x h).elim⟩)))
  let q := qRead M z
  have e := qCode_read (((numerical_cut_spec _).mp (outer_candidate_mem (ProductClopen M laws) E)).1 _ hz)
  have a : cutHas (OuterCandidate M (ProductClopen M laws) E) q := by rwa [cutHas,e]
  obtain ⟨K,k,closed,ke,mass⟩ := compact_inner_from_internal_AD μ ad cancel sub a
  have P : PositiveCut M (read M (ActualMeasure M (ProductClopen M laws)) K) :=
    ⟨qCode (qHalf q),mass _ ((rationalCut_has _ _).mpr (q_half_lt q))⟩
  let Pos := PositivePrefixBank M (RowsOfTapeEvent M K) (TailMeasureBank M laws)
  have L : PositiveCut M (read M (read M (TailMeasureBank M laws) (0 : N M).v) (RowsOfTapeEvent M K)) := by
    rw [tailMeasureBank_root μ ((actualBorel_spec _).mp k).1,← actualMeasure_read _ k]
    exact P
  exact ⟨K,Pos,ke,k,closed,positive_root (rowsOfTapeEvent_sub K) L,
    positivePrefix_witnesses (tailMeasureBank_empty μ),
    raw_local_full_of_tail_extensions extension k closed weights⟩

theorem degree_determination_from_actual_tail_extensions {Borel laws Q W : M.obj}
    (μ : CodedRowProbabilities M Borel laws) (ad : AD M) (cancel : BoundedCutCancel M)
    (tower : FiniteWeightTower M Q W) (extension : TailPositiveExtensions M laws W) :
    Ultra M (Arrays M M.omega) (ActualDegreeFull M laws) ∧ InitialLaw M (ActualDegreeFull M laws) Q ∧
    ∀ U, Ultra M (Arrays M M.omega) U → InitialLaw M U Q → U = ActualDegreeFull M laws :=
  degree_determination_from_actual_compact_test_producer μ ad tower
    (compact_producer_of_actual_tail_extensions μ ad cancel tower.2.1 extension)

end IU862.Native.Arithmetic
end
