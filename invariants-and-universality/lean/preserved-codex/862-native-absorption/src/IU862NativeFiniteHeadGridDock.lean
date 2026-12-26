import IU862NativeActualGridDock

/-! The novel finite first-row weighted inequality can be proved once
for any physical grid-clopen event. This adapter uses it on the
literal shifted law and sections of the original fixed event. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6800000
set_option maxRecDepth 7000

theorem shiftLawBank_step (L : M.obj) (n : N M) :
    ShiftLawBank M (ShiftLawBank M L n) 1 = ShiftLawBank M L (S n) := by
  apply graphOn_eq (shiftLawBank_graph _ _) (shiftLawBank_graph _ _)
  intro i hi
  let j : N M := ⟨i,hi⟩
  have e : asN M i = j := by change asN M j.v = j; exact asN_v j
  rw [e,shiftLawBank_read]
  have a : plus n (plus 1 j) = plus (S n) j := by
    rw [← add_assoc]
    have e : plus n 1 = S n := by change plus n (S 0) = _; rw [ps,p0]
    rw [e]
  rw [a]

theorem shiftLawBank_at_zero (L : M.obj) (n : N M) :
    read M (ShiftLawBank M L n) (0 : N M).v = read M L n.v := by
  rw [shiftLawBank_read,p0]

def HeadHigh (M : Model.{u}) (laws E : M.obj) (q : QPos M) :=
  collect M (fun x => M.mem x (IU882.C M) ∧ cutHas
    (OuterCandidate M (ProductClopen M (ShiftLawBank M laws 1))
      (TapeImage M (Section M 1 (Append M 0 M.empty x) E))) q)

theorem headHigh_spec (laws E : M.obj) (q : QPos M) (x : M.obj) :
    M.mem x (HeadHigh M laws E q) ↔ M.mem x (IU882.C M) ∧ cutHas
      (OuterCandidate M (ProductClopen M (ShiftLawBank M laws 1))
        (TapeImage M (Section M 1 (Append M 0 M.empty x) E))) q :=
  collect_spec _ (sep _ ((V.const (qCode q)).mem
    (vOuterCandidate (V.const _) (vTapeImage (vSection (Num.const 1)
      (vAppend (Num.const 0) (V.const M.empty) (V.root M)) (V.const E)))))) _

/-- Purely finite quantitative first-row bound for every physically
grid-clopen event; the actual independent product and tail values
are already fixed. No arbitrary section or degree law is assumed. -/
def FiniteHeadWeightedBound (M : Model.{u}) :=
  ∀ laws, CodedRowProbabilities M (ActualBorel M) laws → BorelProbability M (read M laws (0 : N M).v) →
    ∀ E (k : N M), GridDecided M E k → ∀ q : QPos M,
      M.sub (OuterCandidate M (ProductClopen M laws) (TapeImage M E))
        (CutAdd M (RationalCut M q) (read M (read M laws (0 : N M).v) (HeadHigh M laws E q)))

theorem headHigh_same_actual_cells {laws K p : M.obj} {n : N M}
    (k : N M) (q : QPos M) :
    HeadHigh M (ShiftLawBank M laws n)
      (Section M n p (GridHull M (RowsOfTapeEvent M K) k)) q = HighCells M laws K p n k q := by
  apply M.ext
  intro x
  rw [headHigh_spec,highCells_spec]
  apply and_congr_right
  intro xC
  obtain ⟨r,rfl⟩ := (C_spec _).mp xC
  rw [view_eq,shiftLawBank_step laws n,section_one_row n ((C_spec _).mpr ⟨r,rfl⟩)]
  unfold CellMass CellSection
  rw [tailMeasureBank_read laws (S n) (sections_raw_sub _ _ _)]

theorem grid_estimate_of_finite_head_bound {laws W : M.obj}
    (represented : GenuineRepresentingRows M laws W) (bound : FiniteHeadWeightedBound M) :
    ActualGridSectionEstimate M laws := by
  let μ := genuine_rows_projective represented
  intro K _ _ n p hp k q
  let Y := GridHull M (RowsOfTapeEvent M K) k
  have m : BorelProbability M (read M (ShiftLawBank M laws n) (0 : N M).v) := by
    rw [shiftLawBank_at_zero]; exact (represented.2.2 n).1
  have h := bound (ShiftLawBank M laws n) (shifted_row_probabilities μ n) m (Section M n p Y) k
    (section_grid_decided (gridHull_gridDecided _ _) hp) q
  rw [shiftLawBank_at_zero,headHigh_same_actual_cells (laws:=laws) (K:=K) (p:=p) (n:=n) k q] at h
  rw [tailMeasureBank_read _ _ (sections_raw_sub _ _ _)]
  exact h

theorem degree_determination_from_finite_head_bound {laws Q W : M.obj}
    (r : GenuineRepresentingRows M laws W) (ad : AD M) (cancel : BoundedCutCancel M)
    (tower : FiniteWeightTower M Q W) (finite : FiniteHeadWeightedBound M) :
    Ultra M (Arrays M M.omega) (ActualDegreeFull M laws) ∧ InitialLaw M (ActualDegreeFull M laws) Q ∧
    ∀ U, Ultra M (Arrays M M.omega) U → InitialLaw M U Q → U = ActualDegreeFull M laws :=
  degree_determination_from_actual_grid_estimate r ad cancel tower (grid_estimate_of_finite_head_bound r finite)

end IU862.Native.Arithmetic
end
