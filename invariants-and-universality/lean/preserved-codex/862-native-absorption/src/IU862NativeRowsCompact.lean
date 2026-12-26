import IU862NativeDegreeTestCore

/-! Transport a closed tape witness to the very same raw row array.
Equality of a finite list of whole rows is stronger than every
physical finite tape-bit prefix needed for this closedness argument. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5800000
set_option maxRecDepth 6500

def RowsOfTapeEvent (M : Model.{u}) (E : M.obj) :=
  collect M (fun r => M.mem r (RawSpace M M.omega) ∧ M.mem (Flatten M r).v E)

theorem rowsOfTapeEvent_spec (E r : M.obj) :
    M.mem r (RowsOfTapeEvent M E) ↔ M.mem r (RawSpace M M.omega) ∧ M.mem (Flatten M r).v E :=
  collect_spec _ (sep _ ((vFlatten (V.root M)).v.mem (V.const E))) _

theorem rowsOfTapeEvent_sub (E : M.obj) : M.sub (RowsOfTapeEvent M E) (RawSpace M M.omega) :=
  fun r h => ((rowsOfTapeEvent_spec E r).mp h).1

theorem rowsOfTapeEvent_unflatten (E : M.obj) (x : Real M) :
    M.mem (Unflatten M x) (RowsOfTapeEvent M E) ↔ M.mem x.v E := by
  rw [rowsOfTapeEvent_spec,flatten_unflatten,and_iff_right (unflatten_raw x)]

theorem flatten_prefix_of_fixed_rows {r t : M.obj} {n : N M}
    (h : Restrict M n.v r = Restrict M n.v t) :
    TapePrefix M n (Flatten M r) (Flatten M t) := by
  intro k e
  have le : lo k ≤ k := by
    have a := cpL (lo k) (hi k)
    rwa [cp_undo_internal] at a
  have j := llt le e
  have rd : read M r (lo k).v = read M t (lo k).v := by
    have b := congrArg (fun A => read M A (lo k).v) h
    rw [at_read (restrict_graph _ _) j,at_read (restrict_graph _ _) j] at b
    exact b
  simp only [flatten_bit,FlatBits,rd]

theorem rowsOfTapeEvent_closed {E : M.obj}
    (negative : ModelOpen M (ClopenDiff M (IU882.C M) E)) :
    RowClosed M (RowsOfTapeEvent M E) := by
  intro t ht tests
  have r := (rawSpace_spec _ _).mpr ht
  refine (rowsOfTapeEvent_spec _ _).mpr ⟨r,?_⟩
  apply Classical.byContradiction
  intro no
  have out : M.mem (Flatten M t).v (ClopenDiff M (IU882.C M) E) :=
    (clopenDiff_spec _ _ _).mpr ⟨(C_spec _).mpr ⟨_,rfl⟩,no⟩
  obtain ⟨n,h⟩ := negative.2 (Flatten M t) out
  obtain ⟨u,mem,_,pre⟩ := tests n
  have v := h _ (flatten_prefix_of_fixed_rows pre.symm)
  exact ((clopenDiff_spec _ _ _).mp v).2 ((rowsOfTapeEvent_spec _ _).mp mem).2

theorem rowsOfTapeEvent_projects {E A : M.obj} (s : M.sub E (DegreePullback M A)) :
    ProjectsInto M (RowsOfTapeEvent M E) A := by
  intro x hx r hr h
  have v := ((rowsOfTapeEvent_spec E r).mp h).2
  have z := (degreePullback_real A (Flatten M r)).mp (s _ v)
  unfold TapeDegrees at z
  rwa [unflatten_flatten ((rawSpace_spec _ _).mpr hr.1),degreeGraph_represents hr hx] at z

theorem rowsOfTapeEvent_prefix_projects {E A : M.obj} {n : N M}
    (s : ∀ x : Real M, M.mem x.v E → ¬ M.mem (Restrict M n.v (TapeDegrees M x)) A)
    {p t : M.obj} (pA : M.mem p (Arrays M n.v)) (hr : RepresentsRows M n.v p (Restrict M n.v t))
    (tr : Maps M M.omega (IU882.C M) t) (h : M.mem t (RowsOfTapeEvent M E)) : ¬ M.mem p A := by
  have v := ((rowsOfTapeEvent_spec E t).mp h).2
  have a := s _ v
  unfold TapeDegrees at a
  rwa [unflatten_flatten ((rawSpace_spec _ _).mpr tr),degreeGraph_restrict (nat_sub_omega n),
    degreeGraph_represents hr pA] at a

end IU862.Native.Arithmetic
end
