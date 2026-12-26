import IU862NativePhysicalHeadValues
import IU862NativeCountableHeadUpper
import IU862NativeBoundedCancel

/-! Final actual finite head estimate used by internal compact test
construction. The numerical lemma is applied to the three physically
keyed rosters of this same grid, not to an abstract product law. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6800000
set_option maxRecDepth 7300

theorem clopen_is_borel {E : M.obj} (e : InternallyClopen M E) : M.mem E (ActualBorel M) :=
  actualBorel_open ⟨e.1,tapeLocal_open e.2.choose_spec⟩

theorem actual_finite_head_weighted_bound (ad : AD M) : FiniteHeadWeightedBound M := by
  intro laws μ head E k gr q
  obtain ⟨n,kh,kt⟩ := headTail_succ_depth_widen k (GridDepth k)
  let h := HeadDepth (S n)
  let a := ActualMeasure M (ProductClopen M laws)
  let row := read M laws (0 : N M).v
  let A := TapeImage M E
  let B := HeadHigh M laws E q
  let JR := PhysicalHeadRoster M E h
  let WR := LabelRoster M (IU882.C M) h
  let HR := LabelRoster M B h
  let J := Values M a JR
  let W := Values M row WR
  let H := Values M row HR
  have ac : BorelProbability M a := (actual_borel_product_probability ad μ).1
  have jb : Maps M M.omega (ActualBorel M) JR := physicalHeadRoster_borel gr kt
  have wb : Maps M M.omega (ActualBorel M) WR := labelRoster_borel _ _
  have hb : Maps M M.omega (ActualBorel M) HR := labelRoster_borel _ _
  have bCl : InternallyClopen M B := headHigh_clopen_from_grid gr q
  have cLoc : TapeLocal M (IU882.C M) h := fun x y _ =>
    iff_of_true ((C_spec _).mpr ⟨x,rfl⟩) ((C_spec _).mpr ⟨y,rfl⟩)
  have bLoc : TapeLocal M B h := tapeLocal_mono (headHigh_local_from_grid gr q) kh
  have jVal : read M a A = CountableCutSum M J := by
    have e := ac.2.2.2 JR jb (physicalHeadRoster_disjoint E h)
    rwa [show RosterUnion M JR = A from physicalHeadRoster_union gr kh] at e
  have wVal : CountableCutSum M W = CutOne M := by
    have e := labelRoster_probability head (fun _ z => z) cLoc
    exact e.symm.trans head.2.2.1
  have hVal : read M row B = CountableCutSum M H := labelRoster_probability head bCl.1 bLoc
  have est := countable_head_grid_upper (probability_values_maps ac jb)
    (probability_values_maps head wb) (probability_values_maps head hb)
    (rationalCut_mem q) (physical_head_values μ ad head gr q n kt) wVal
  change M.sub (CountableCutSum M J) (CutAdd M (RationalCut M q) (CountableCutSum M H)) at est
  rw [← jVal,← hVal,show read M a A = OuterCandidate M (ProductClopen M laws) A
    from actualMeasure_read _ (clopen_is_borel (gridTape_clopen gr))] at est
  exact est

theorem degree_determination_from_actual_tower {laws Q W : M.obj}
    (r : GenuineRepresentingRows M laws W) (ad : AD M) (tower : FiniteWeightTower M Q W) :
    Ultra M (Arrays M M.omega) (ActualDegreeFull M laws) ∧ InitialLaw M (ActualDegreeFull M laws) Q ∧
    ∀ U, Ultra M (Arrays M M.omega) U → InitialLaw M U Q → U = ActualDegreeFull M laws :=
  degree_determination_from_finite_head_bound r ad bounded_cut_cancel tower (actual_finite_head_weighted_bound ad)

end IU862.Native.Arithmetic
end
