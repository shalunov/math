import IU862NativeRationalBorelProduct
import IU862NativeBoundedCancel

/-! Cancellation of bounded numerical cuts and positive closed subsets
of positive Borel sets for the actual same-model measure. -/

open IU16410 IU823FO IU882 Classical
noncomputable section

namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500

theorem outer_split_full {v E : M.obj} (ad : AD M)
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (bE : M.mem E (ActualBorel M)) :
    CutOne M = CutAdd M (OuterCandidate M v E) (OuterCandidate M v (ClopenDiff M (IU882.C M) E)) := by
  have split := outer_split_eq w (every_borel_caratheodory ad w bE)
    (fun _ h => h : M.sub (IU882.C M) (IU882.C M))
  have el := ((actualBorel_spec E).mp bE).1
  have meet : TapeMeet M (IU882.C M) E = E := by
    apply M.ext
    intro x
    exact (tapeMeet_spec _ _ _).trans ⟨And.right, fun h => ⟨el _ h,h⟩⟩
  rw [outer_agrees_clopen w (clopen_full M),w.2.2.1,meet] at split
  exact split

theorem actual_measure_positive_closed_subset {v E : M.obj} (ad : AD M)
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (bE : M.mem E (ActualBorel M)) (pos : PositiveCut M (read M (ActualMeasure M v) E)) :
    ∃ K, M.mem K (ActualBorel M) ∧ M.sub K E ∧
      TapeOpen M (fun x => ¬ M.mem x.v K) ∧ PositiveCut M (read M (ActualMeasure M v) K) := by
  rw [actualMeasure_read v bE] at pos
  obtain ⟨x,hx⟩ := pos
  let P := OuterCandidate M v E
  let F := ClopenDiff M (IU882.C M) E
  let Q := OuterCandidate M v F
  have p := outer_candidate_mem v E
  have q := outer_candidate_mem v F
  let r := qRead M x
  have d := qCode_read (((numerical_cut_spec _).mp p).1 x hx)
  have hr : cutHas P r := by rwa [cutHas,d]
  let e := qHalf r
  have e' := rationalCut_mem e
  have hr1 : QLt r (qOne M) :=
    (rationalCut_has _ _).mp (outer_candidate_bounded w ((actualBorel_spec E).mp bE).1 _ hr)
  have be : M.sub (RationalCut M e) (CutOne M) := by
    intro a ha
    obtain ⟨ac,ar⟩ := (rationalCut_spec _ _).mp ha
    exact (rationalCut_spec _ _).mpr ⟨ac,qLt_trans ar (qLt_trans (q_half_lt r) hr1)⟩
  have bF : M.mem F (ActualBorel M) := (actualBorel_sigma M).2.2.1 E bE
  have subF : M.sub F (IU882.C M) := ((actualBorel_spec F).mp bF).1
  obtain ⟨U,u,approx⟩ := outer_approach_open w subF e
  let K := ClopenDiff M (IU882.C M) U
  have bU := actualBorel_open u.1
  have bK : M.mem K (ActualBorel M) := (actualBorel_sigma M).2.2.1 U bU
  have subK : M.sub K E := by
    intro z hz
    obtain ⟨hc,hu⟩ := (clopenDiff_spec _ _ _).mp hz
    by_cases he : M.mem z E
    · exact he
    · exact (hu (u.2 z ((clopenDiff_spec _ _ _).mpr ⟨hc,he⟩))).elim
  have outside (z : Real M) : ¬ M.mem z.v K ↔ M.mem z.v U := by
    constructor
    · intro hk
      by_cases hu : M.mem z.v U
      · exact hu
      · exact (hk ((clopenDiff_spec _ _ _).mpr ⟨(C_spec _).mpr ⟨z,rfl⟩,hu⟩)).elim
    · intro hu hk
      exact ((clopenDiff_spec _ _ _).mp hk).2 hu
  have opened : TapeOpen M (fun z => ¬ M.mem z.v K) := by
    intro z hz
    obtain ⟨n,hn⟩ := u.1.2 z ((outside z).mp hz)
    exact ⟨n,fun a ha => (outside a).mpr (hn a ha)⟩
  refine ⟨K,bK,subK,opened,?_⟩
  rw [actualMeasure_read v bK]
  apply Classical.byContradiction
  intro none
  have zero : OuterCandidate M v K = M.empty := by
    apply M.ext
    intro z
    exact ⟨fun h => (none ⟨z,h⟩).elim,fun h => (M.empty_spec _ h).elim⟩
  have qU := outer_split_full ad w bU
  change CutOne M = CutAdd M (OuterCandidate M v U) (OuterCandidate M v K) at qU
  rw [zero,cut_add_zero (outer_candidate_mem v U)] at qU
  have enough : M.sub (CutOne M) (CutAdd M Q (RationalCut M e)) := by
    rw [qU,outer_agrees_open w u.1]
    exact approx
  have qE := outer_split_full ad w bE
  change CutOne M = CutAdd M P Q at qE
  have hh : M.sub (CutAdd M P Q) (CutAdd M (RationalCut M e) Q) := by
    rw [← qE,cutAdd_comm e' q]
    exact enough
  have small := bounded_cut_cancel P (RationalCut M e) Q p e' q
    (outer_candidate_bounded w ((actualBorel_spec E).mp bE).1) be (outer_candidate_bounded w subF) hh
  have impossible := (rationalCut_has e r).mp (small _ hr)
  exact qLt_irrefl r (qLt_trans impossible (q_half_lt r))

end IU862.Native.Arithmetic
