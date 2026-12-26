import IU862NativeTailProductBank

/-! Physical compact sections on the actual shifted product law.
Every finite approximation is the same original grid hull, not a
new representative choice or an assumed measured section. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6400000
set_option maxRecDepth 7000

theorem sections_raw_sub (n : N M) (p K : M.obj) :
    M.sub (Section M n p K) (RawSpace M M.omega) :=
  fun t h => ((section_spec n p K t).mp h).1

theorem tapeImage_sub (K : M.obj) : M.sub (TapeImage M K) (IU882.C M) :=
  fun x h => ((tapeImage_spec K x).mp h).1

theorem section_of_closed_tape_open_complement {K p : M.obj} {n : N M}
    (hp : M.mem p (RawSpace M n.v)) (closed : ModelOpen M (ClopenDiff M (IU882.C M) K)) :
    ModelOpen M (ClopenDiff M (IU882.C M) (TapeImage M (Section M n p (RowsOfTapeEvent M K)))) := by
  refine ⟨tapeDiff_sub (fun _ x => x),?_⟩
  intro x e
  have no := ((clopenDiff_spec _ _ _).mp e).2
  have X : ¬ M.mem (Flatten M (Splice M n p (Unflatten M x))).v K := by
    intro yes
    apply no
    apply (tapeImage_spec _ _).mpr
    refine ⟨(C_spec _).mpr ⟨x,rfl⟩,?_⟩
    rw [view_eq,section_spec,rowsOfTapeEvent_spec]
    exact ⟨unflatten_raw x,splice_in_raw _ hp (unflatten_raw x),yes⟩
  let z := Flatten M (Splice M n p (Unflatten M x))
  have zmem := (clopenDiff_spec _ _ _).mpr
    (show M.mem z.v (IU882.C M) ∧ ¬ M.mem z.v K from ⟨(C_spec _).mpr ⟨z,rfl⟩,X⟩)
  obtain ⟨k,loc⟩ := closed.2 z zmem
  refine ⟨S (cp k k),?_⟩
  intro y pre
  have g : GridAgree M k (Unflatten M x) (Unflatten M y) := by
    apply tape_prefix_controls_grid
    rwa [flatten_unflatten,flatten_unflatten]
  have agree := splice_grid (n:=n) (grid_refl k p) g
  have t := loc _ (grid_controls_tape_prefix agree)
  refine (clopenDiff_spec _ _ _).mpr ⟨(C_spec _).mpr ⟨_,rfl⟩,?_⟩
  intro h
  have m := ((tapeImage_spec _ _).mp h).2
  rw [view_eq,section_spec,rowsOfTapeEvent_spec] at m
  exact ((clopenDiff_spec _ _ _).mp t).2 m.2.2

theorem section_of_closed_tape_borel {K p : M.obj} {n : N M}
    (hp : M.mem p (RawSpace M n.v)) (closed : ModelOpen M (ClopenDiff M (IU882.C M) K)) :
    M.mem (TapeImage M (Section M n p (RowsOfTapeEvent M K))) (ActualBorel M) := by
  let A := TapeImage M (Section M n p (RowsOfTapeEvent M K))
  have e : ClopenDiff M (IU882.C M) (ClopenDiff M (IU882.C M) A) = A := by
    apply M.ext
    intro z
    simp only [clopenDiff_spec]
    exact ⟨fun ⟨a,b⟩ => Classical.byContradiction (fun h => b ⟨a,h⟩),
      fun h => ⟨tapeImage_sub _ z h,fun b => b.2 h⟩⟩
  change M.mem A (ActualBorel M)
  rw [← e]
  exact (actualBorel_sigma M).2.2.1 _
    (actualBorel_open (section_of_closed_tape_open_complement hp closed))

theorem rowsOfClosedTape_gridHull {K : M.obj} (closed : ModelOpen M (ClopenDiff M (IU882.C M) K))
    (r : M.obj) :
    M.mem r (RowsOfTapeEvent M K) ↔ ∀ k : N M, M.mem r (GridHull M (RowsOfTapeEvent M K) k) := by
  constructor
  · exact fun h k => (gridHull_spec _ _ _).mpr ⟨rowsOfTapeEvent_sub _ _ h,r,h,grid_refl k r⟩
  · intro all
    have raw := ((gridHull_spec _ _ _).mp (all 0)).1
    refine (rowsOfTapeEvent_spec _ _).mpr ⟨raw,?_⟩
    apply Classical.byContradiction
    intro no
    have x := (clopenDiff_spec _ _ _).mpr
      (show M.mem (Flatten M r).v (IU882.C M) ∧ _ from ⟨(C_spec _).mpr ⟨_,rfl⟩,no⟩)
    obtain ⟨k,hlocal⟩ := closed.2 _ x
    obtain ⟨_,u,mem,grid⟩ := (gridHull_spec _ _ _).mp (all k)
    exact ((clopenDiff_spec _ _ _).mp (hlocal _ (grid_controls_tape_prefix grid))).2
      ((rowsOfTapeEvent_spec _ _).mp mem).2

theorem closedTape_sectionBank_intersection {K : M.obj}
    (closed : ModelOpen M (ClopenDiff M (IU882.C M) K))
    (n : N M) (p x : M.obj) :
    M.mem x (TapeImage M (Section M n p (RowsOfTapeEvent M K))) ↔
      ∀ k : N M, M.mem x (read M (TapeSectionBank M n p (RowsOfTapeEvent M K)) k.v) := by
  simp only [tapeSectionBank_read,tapeImage_spec,section_spec]
  constructor
  · exact fun ⟨a,b,c⟩ k => ⟨a,b,(rowsOfClosedTape_gridHull closed _).mp c k⟩
  · intro h
    exact ⟨(h 0).1,(h 0).2.1,(rowsOfClosedTape_gridHull closed _).mpr (fun k => (h k).2.2)⟩

theorem tail_closedSection_is_inf {Borel laws K p : M.obj} {n : N M}
    (μ : CodedRowProbabilities M Borel laws) (ad : AD M) (cancel : BoundedCutCancel M)
    (hp : M.mem p (RawSpace M n.v)) (closed : ModelOpen M (ClopenDiff M (IU882.C M) K)) :
    CutInf M (NumberCuts M)
      (Values M (ActualMeasure M (ProductClopen M (ShiftLawBank M laws n)))
        (TapeSectionBank M n p (RowsOfTapeEvent M K)))
      (read M (read M (TailMeasureBank M laws) n.v) (Section M n p (RowsOfTapeEvent M K))) := by
  let R := RowsOfTapeEvent M K
  let G := TapeSectionBank M n p R
  have cm : Maps M M.omega (ActualBorel M) G := by
    let j := Num.norm (V.root M)
    have g : GraphOn M M.omega G (fun k => TapeImage M (Section M n p (GridHull M R (asN M k)))) :=
      internal_graph_spec (vTapeImage (vSection (Num.const n) (V.const p) (vGridHull R j)))
    apply maps_of_graph g
    intro i hi
    let k : N M := ⟨i,hi⟩
    have a := tapeSectionBank_clopen hp R k
    rw [tapeSectionBank_read] at a
    change M.mem (TapeImage M (Section M n p (GridHull M R (asN M k.v)))) (ActualBorel M)
    rw [asN_v]
    exact actualBorel_open ⟨a.1,tapeLocal_open a.2.choose_spec⟩
  have H := numeric_product_continuity_above ad (shifted_row_probabilities μ n) cancel G
    (TapeImage M (Section M n p R)) cm (section_of_closed_tape_borel hp closed)
    (tapeSectionBank_decreasing n p R) (closedTape_sectionBank_intersection closed n p)
  rw [tailMeasureBank_read laws n (sections_raw_sub _ _ _),← actualMeasure_read _
    (section_of_closed_tape_borel hp closed)]
  exact H

end IU862.Native.Arithmetic
end
