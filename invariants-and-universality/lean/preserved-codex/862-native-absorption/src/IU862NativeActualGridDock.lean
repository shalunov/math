import IU862NativeHighCells
import IU862NativeActualTailProducer

/-! The exact remaining finite weighted estimate is connected to the
compact-limit construction and the represented degree law. This
receiver has no full-event or quotient-law hypothesis. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6900000
set_option maxRecDepth 7400

def ActualGridSectionEstimate (M : Model.{u}) (laws : M.obj) :=
  ∀ K, M.mem K (ActualBorel M) → ModelOpen M (ClopenDiff M (IU882.C M) K) →
    ∀ (n : N M) (p : M.obj), M.mem p (RawSpace M n.v) →
    ∀ (k : N M) (q : QPos M),
      M.sub (read M (read M (TailMeasureBank M laws) n.v)
        (Section M n p (GridHull M (RowsOfTapeEvent M K) k)))
        (CutAdd M (RationalCut M q) (read M (read M laws n.v) (HighCells M laws K p n k q)))

def GenuineRepresentingRows (M : Model.{u}) (laws W : M.obj) :=
  Maps M M.omega (MapSpace M (ActualBorel M) (NumberCuts M)) laws ∧
  Maps M M.omega (M.power (M.power (Deg M))) W ∧
  ∀ n : N M, BorelProbability M (read M laws n.v) ∧ Ultra M (Deg M) (read M W n.v) ∧
    RowRepresentsDegreeLaw M (read M laws n.v) (read M W n.v)

theorem genuine_rows_projective {laws W : M.obj} (r : GenuineRepresentingRows M laws W) :
    CodedRowProbabilities M (ActualBorel M) laws := by
  refine ⟨r.1,?_,fun n => (r.2.2 n).1.2.2.1,?_⟩
  · intro n x
    have e := tapeCylinder_clopen n x
    exact actualBorel_open ⟨e.1,tapeLocal_open e.2.choose_spec⟩
  · intro n E F G e f g partition disjoint
    have h := (r.2.2 n).1
    have e0 : E = TapeUnion M F G := M.ext _ _ (fun z => (partition z).trans (tapeUnion_spec _ _ _).symm)
    rw [e0,probability_add_two h f g disjoint,
      cutOperator_read false (h.1.2 _ f) (h.1.2 _ g)]

theorem q_quarter_pair_lt (z : QPos M) : QLt (qAdd (qHalf (qHalf z)) (qHalf (qHalf z))) z :=
  (qEq_lt_left (q_half_pair (qHalf z))).mpr (q_half_lt _)

theorem tail_positive_extensions_of_grid_estimate {laws W : M.obj}
    (r : GenuineRepresentingRows M laws W) (ad : AD M) (cancel : BoundedCutCancel M)
    (finite : ActualGridSectionEstimate M laws) :
    TailPositiveExtensions M laws W := by
  let μ := genuine_rows_projective r
  intro K k closed n p hp positive
  let T := TailMeasureBank M laws
  let R := RowsOfTapeEvent M K
  let g := read M laws n.v
  have prob := (r.2.2 n).1
  have weight := (r.2.2 n).2.1
  have rep := (r.2.2 n).2.2
  obtain ⟨z,hz⟩ := positive
  have c : M.mem (read M (read M T n.v) (Section M n p R)) (NumberCuts M) := by
    rw [tailMeasureBank_read laws n (sections_raw_sub _ _ _)]
    exact outer_candidate_mem _ _
  let a := qRead M z
  have acode := qCode_read (((numerical_cut_spec _).mp c).1 _ hz)
  have a0 : cutHas (read M (read M T n.v) (Section M n p R)) a := by
    rwa [cutHas,acode]
  let q := qHalf (qHalf a)
  have bank (j : N M) : cutHas (read M g (HighCells M laws K p n j q)) q := by
    let raw := Section M n p (GridHull M R j)
    have inclusion : M.sub (Section M n p R) raw := by
      intro t x
      rw [section_spec] at x ⊢
      exact ⟨x.1,(rowsOfClosedTape_gridHull closed _).mp x.2 j⟩
    have finiteMass : cutHas (read M (read M T n.v) raw) a := by
      rw [tailMeasureBank_read laws n (sections_raw_sub _ _ _)] at a0 ⊢
      exact outer_candidate_mono (tapeImage_mono inclusion) _ a0
    have b := finite K k closed n p hp j q _ finiteMass
    have openB := highCells_clopen hp (laws:=laws) (K:=K) q j
    have mb := prob.1.2 _ (actualBorel_open ⟨openB.1,tapeLocal_open openB.2.choose_spec⟩)
    rw [cutAdd_comm (rationalCut_mem q) mb] at b
    exact Classical.byContradiction (fun out =>
      cut_slack_not_above mb out (q_quarter_pair_lt a) b)
  have pos := highLimit_positive hp prob cancel q q bank
  have w := represented_row_positive_degree_image prob weight rep (highLimit_borel hp q) pos
  apply weight.mono w
  rintro d _ ⟨x,xf,xd⟩
  exact ⟨x,xd,highLimit_good_child μ ad cancel hp closed q x xf⟩

theorem degree_determination_from_actual_grid_estimate {laws Q W : M.obj}
    (r : GenuineRepresentingRows M laws W) (ad : AD M) (cancel : BoundedCutCancel M)
    (tower : FiniteWeightTower M Q W) (finite : ActualGridSectionEstimate M laws) :
    Ultra M (Arrays M M.omega) (ActualDegreeFull M laws) ∧ InitialLaw M (ActualDegreeFull M laws) Q ∧
    ∀ U, Ultra M (Arrays M M.omega) U → InitialLaw M U Q → U = ActualDegreeFull M laws :=
  degree_determination_from_actual_tail_extensions (genuine_rows_projective r) ad cancel tower
    (tail_positive_extensions_of_grid_estimate r ad cancel finite)

end IU862.Native.Arithmetic
end
