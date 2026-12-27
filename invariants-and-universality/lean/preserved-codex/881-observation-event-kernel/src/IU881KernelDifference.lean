import IU881KernelRails
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}

/-- Strict comparison by cancellation. The forward implication also
supplies the unit bound on the rational needed by bounded_cut_cancel. -/
theorem nested_rail_test (l : M.mem L (NumberCuts M)) (t : M.mem T (NumberCuts M))
    (u : M.sub L (CutOne M)) (v : M.sub T (CutOne M)) (q : QPos M) :
    cutHas L q ↔ ¬ M.sub (CutAdd M L T) (CutAdd M (RationalCut M q) T) := by
  have a := rationalCut_mem q
  constructor
  · intro h k
    have b := subChain (rational_cut_below_positive l h) u
    have c := bounded_cut_cancel _ _ _ l a t u b v k
    exact qLt_irrefl q ((rationalCut_has _ _).mp (c _ h))
  intro h
  exact Classical.byContradiction fun w =>
    h (cut_add_mono l t a t (rational_not_mem l w) (subId _))

theorem difference_test (ad : AD M) (s : historySets d) (x : M.mem X (ActualBorel M))
    (y : M.mem Y (ActualBorel M)) (u : M.sub Y X) (q : QPos M) (z : Real M) :
    cutHas (eventValue d (ClopenDiff M X Y) z) q ↔
      ¬ M.sub (eventValue d X z) (CutAdd M (RationalCut M q) (eventValue d Y z)) := by
  have m := event_probability d ad s z
  have h := borel_diff_two x y
  have g := probability_add_two m h y (disjoint_diff X Y)
  rw [split_diff u] at g
  unfold eventValue
  rw [g]
  exact nested_rail_test (m.1.2 _ h) (m.1.2 _ y)
    (probability_cut_bounded m h) (probability_cut_bounded m y) q

theorem readable_diff (ad : AD M) (s : historySets d) (x : M.mem X (readableEvents d))
    (y : M.mem Y (readableEvents d)) (u : M.sub Y X) :
    M.mem (ClopenDiff M X Y) (readableEvents d) := by
  obtain ⟨b,a⟩ := (readable_spec d ad s _).mp x
  obtain ⟨c,v⟩ := (readable_spec d ad s _).mp y
  have f := borel_diff_two b c
  refine (readable_spec d ad s _).mpr ⟨f,fun z => eventValueV d (V.const _) z,
    eventValue_cut d ad s f,fun q => ?_⟩
  have t := ((a.sub ((fixedRails (rationalCut_mem q)).add v)).neg).of_iff
    (fun z => (difference_test d ad s b c u q z).symm)
  exact t.borel

end IU881.Freeze
