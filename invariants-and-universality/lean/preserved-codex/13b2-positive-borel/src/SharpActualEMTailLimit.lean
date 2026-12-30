import SharpActualEMReceiverTails
import SharpActualEMBoundedHistory
import SharpActualEMOmegaHull

set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ i U : V.obj} {J I P : V.obj → Prop}

/-- The successor witness exists in the ambient class. The universal
part of the formula only has to hold for members of that class. -/
private theorem emTailSucc {x : V.obj} (I : V.obj → Prop) (s : Nat → V.obj) :
    sharpClassSat V.mem I (push (V.succ x) (push x s)) sharpEMSuccFormula := by
  intro deny
  apply deny ((V.mem_succ _ _).mpr (.inr rfl))
  intro z _ bad
  apply bad (fun zx => (V.mem_succ _ _).mpr (.inl zx))
  intro zs nz
  exact ((V.mem_succ _ _).mp zs).elim (fun zx => (nz zx).elim) id

/-- An elementary transitive cut cannot stop at a successor if its
ordinal height is itself in the larger class. -/
theorem sharp_actual_em_image_cut_limit (oi : V.Ordinal i) (ii : I i)
    (cut : imageCut V I P i U) : ¬ ∃ j, V.mem j i ∧ i = V.succ j := by
  rintro ⟨j,ji,rfl⟩
  obtain ⟨tr,_,seg,elem⟩ := cut
  have ju := (seg _ (ord_mem oi ji)).mpr ji
  let s := push j (V.env j)
  have su (n : Nat) : V.mem (s n) U := by cases n <;> exact ju
  have ex : sharpClassSat V.mem I s (emEx sharpEMSuccFormula) :=
    fun no => no _ ii (emTailSucc I (V.env j))
  have reflected := (elem.2 s su (emEx sharpEMSuccFormula)).mpr ex
  apply reflected
  intro y yu hy
  have e := (sharp_actual_em_succ_formula tr yu ju (V.env j)).mp hy
  exact not_self V _ ((seg _ oi).mp (e ▸ yu))

/-- The ordinal height belongs to the literal marked class by the
actual history at its successor. This requires no ordinals above the
height to be present in the bounded cut. -/
theorem sharp_actual_em_forcing_tail_limit (bg : V.sub B γ)
    (h : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) γ)
    (hi : J i) : ¬ ∃ j, V.mem j i ∧ i = V.succ j := by
  obtain ⟨oi,gi⟩ := h.ord i hi
  obtain ⟨U,cut,_⟩ := h.cuts i hi
  have os := sharp_em_succ_ordinal oi
  obtain ⟨Y,level,_,_,sub,_⟩ := sharp_actual_em_history_level bg os
    ((V.mem_succ _ _).mpr (.inl gi))
  have ii : sharpLiteralConstructible V B i :=
    ⟨_,Y,os,level,sub _ ((V.mem_succ _ _).mpr (.inr rfl))⟩
  exact sharp_actual_em_image_cut_limit oi ii cut

end IU13B2.Dyadic.InternalTree.Loom
