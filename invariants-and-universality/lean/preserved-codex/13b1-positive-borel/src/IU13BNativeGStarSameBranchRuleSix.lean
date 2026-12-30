import RelayGStarTypedNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
open IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.NativeGstar
variable {M : ZFCModel.{0}}

/-- The literal nonroot rule reads the dated earlier row of the same
history. Once its old and new words are restrictions of one actual
branch, the predecessor clause is forced, not a new semantic promise. -/
theorem actual_rule_six_from_same_branch
    {n l k j t old branch u oldType lens words subtypes exceeds : M.obj}
    (lw : M.mem l n) (jw : M.mem j M.omega) (kj : k = M.succ j)
    (oldMap : M.Map old j M.omega) (newMap : M.Map t k M.omega)
    (bm : M.Map branch M.omega M.omega)
    (oldRead : M.sub old branch) (newRead : M.sub t branch)
    (len : M.atPair lens l j) (word : M.atPair words l old)
    (type : M.atPair subtypes l oldType) (ext : M.atPair exceeds u oldType) :
    GStarNonroot M n l k t u lens words subtypes exceeds := by
  refine ⟨lw,j,old,oldType,len,word,type,⟨jw,kj,oldMap,?_⟩,ext⟩
  intro i hi
  have iNew : M.mem i k := kj.symm ▸ (M.mem_succ _ _).mpr (.inl hi)
  have oldHit := oldRead _ (oldMap.2 _ hi).2
  have newHit := newRead _ (newMap.2 _ iNew).2
  exact (map_at bm oldHit).symm.trans (map_at bm newHit)

/-- Instantiation at the actual earlier history-table reads avoids
postulating a separately chosen predecessor or subtype. -/
theorem actual_rule_six_from_selected_row
    {n l k t branch u lens words subtypes exceeds Words Types : M.obj}
    (lw : M.mem l n)
    (lm : M.Map lens n M.omega) (wm : M.Map words n Words) (sm : M.Map subtypes n Types)
    (kj : k = M.succ (M.app lens l))
    (om : M.Map (M.app words l) (M.app lens l) M.omega)
    (tm : M.Map t k M.omega) (bm : M.Map branch M.omega M.omega)
    (oldRead : M.sub (M.app words l) branch) (newRead : M.sub t branch)
    (ext : M.atPair exceeds u (M.app subtypes l)) :
    GStarNonroot M n l k t u lens words subtypes exceeds :=
  actual_rule_six_from_same_branch lw (lm.2 _ lw).1 kj om tm bm oldRead newRead
    (lm.2 _ lw).2 (wm.2 _ lw).2 (sm.2 _ lw).2 ext

end IU13B1.NativeGstar
