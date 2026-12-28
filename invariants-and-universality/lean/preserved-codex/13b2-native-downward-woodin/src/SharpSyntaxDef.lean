import SharpTruthTable
import SharpDefinableSuccessor
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {D A L R Q H K : V.obj}

/-- One literal relative-constructible Def step from a ranked
syntax and assignment graph. Entry maps the marked (formula with
parameter tuple, proposed point) to its full evaluation request. -/
theorem sharp_def_step_from_ranked_syntax (U I Entry : V.obj)
    (rank : V.Map K D V.omega) (children : sharpChildren V D K L R H) :
    ∃ S T W,
      (∀ i, V.mem i S ↔ V.mem i D ∧ sharpTruthStep V A L R Q H S i) ∧
      (∀ i x, V.mem i I → V.mem x U →
        (V.atPair T i x ↔ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d S)) ∧
      (∀ B, V.mem B W ↔
        ∃ i, V.mem i I ∧ ∀ x, V.mem x B ↔
          V.mem x U ∧ (∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d S)) := by
  obtain ⟨S,hS⟩ := sharp_internal_tarski rank children
  obtain ⟨T,rel⟩ := V.relate I U (push Entry (V.env S))
    (fun s => ∃ e d, e = V.ordered (s 0) (s 1) ∧ V.atPair (s 2) e d ∧ V.mem d (s 3))
    (by int16410)
  have table (i x : V.obj) (hi : V.mem i I) (hx : V.mem x U) :
      V.atPair T i x ↔ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d S := by
    refine (rel.2 i x hi hx).trans ?_
    constructor
    · rintro ⟨_,d,rfl,h,w⟩
      exact ⟨d,h,w⟩
    · rintro ⟨d,h,w⟩
      exact ⟨_,d,rfl,h,w⟩
  obtain ⟨W,hW,_⟩ := sharp_definable_successor U I T
  refine ⟨S,T,W,hS,table,?_⟩
  intro B
  rw [hW B]
  constructor
  · rintro ⟨i,hi,h⟩
    refine ⟨i,hi,fun x => (h x).trans ?_⟩
    exact and_congr_right (fun hx => table i x hi hx)
  · rintro ⟨i,hi,h⟩
    refine ⟨i,hi,fun x => (h x).trans ?_⟩
    exact and_congr_right (fun hx => (table i x hi hx).symm)

end IU13B2.Dyadic.InternalTree.Loom
