import IU13BNativeOrdinalTree

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B.ModelBT.Wadge

namespace IU13B1.NativeProjection

variable {M : ZFCModel.{0}} {F d κ T n p g : M.obj}

/-- An actual node projects to the exact matching node at every smaller
internal length; this includes nonstandard finite lengths in the model. -/
theorem rankedTree_prefix (treeCode : RankedTree M F d κ T)
    (full : M.mem (M.ordered n (M.ordered p g)) T)
    (m : M.obj) (hm : M.mem m M.omega) (sub : M.sub m n) :
    ∃ q h, M.sub q m ∧ (∀ i, M.mem i m → (M.mem i q ↔ M.mem i p)) ∧
      M.sub h g ∧ M.mem (M.ordered m (M.ordered q h)) T := by
  obtain ⟨_,_,v,gm,win⟩ := (rankedTree_at treeCode).mp full
  obtain ⟨q,cut⟩ := M.cut m (M.env p) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  have qsub : M.sub q m := fun i h => ((cut i).mp h).1
  have bits (i) (hi : M.mem i m) : M.mem i q ↔ M.mem i p :=
    (cut i).trans (and_iff_right hi)
  obtain ⟨h,hh,hs⟩ := restrict_map gm sub
  have eq (i) (hi : M.mem i m) : M.app h i = M.app g i :=
    (map_at gm (hs _ (hh.2 _ hi).2)).symm
  refine ⟨q,h,qsub,bits,hs,(rankedTree_at treeCode).mpr ⟨hm,qsub,?_,hh,?_⟩⟩
  · intro s t i j sf tf st di dj hi hj qp
    exact (bits _ hi).mpr (v _ _ _ _ sf tf st di dj (sub _ hi) (sub _ hj) ((bits _ hj).mp qp))
  · intro s t i j sf tf di dj hi hj qi qj st
    rw [eq _ hi,eq _ hj]
    exact win _ _ _ _ sf tf di dj (sub _ hi) (sub _ hj) ((bits _ hi).mp qi) ((bits _ hj).mp qj) st

end IU13B1.NativeProjection
