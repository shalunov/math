import UpperRankModel
import RelayActualRankStageNative
import SharpMarkedRosterIn

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}} {κ H : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v

private theorem actual_rank_ordinal_is_below (a : (V).obj) (oa : (V).Ordinal a) :
    M.mem a.val κ :=
  ordinal_in_actual_rank h.1.1 v (at_top _ _) ((RankSets.ordinal_iff h v a).mp oa) a.property

/-- Do the original marked-tape coding and marked decoding INSIDE the
literal Vκ model. Its original address bound is an actual ambient
ordinal below κ. Thus the ambient good-indiscernible hypothesis can be
applied to its very same bounded mark, while the recovered set is in
the literal internal L[B] of Vκ, not just ambient L[B]. -/
theorem sharp_actual_rank_root_code (x : (V).obj) :
    ∃ α X R β f B T g : (V).obj,
      Marked V α X R β f B T g x ∧
      M.mem α.val κ ∧ M.mem β.val κ ∧ M.sub B.val β.val ∧ M.sub B.val κ ∧
      sharpLiteralConstructible V B x ∧ sharpLiteralConstructible V B g ∧
        sharpLiteralConstructible V B T := by
  obtain ⟨α,X,R,β,f,B,T,g,t⟩ := encode_root V x
  have αk := actual_rank_ordinal_is_below h v α t.addresses.square.1
  have βk := actual_rank_ordinal_is_below h v β t.addresses.ord
  have sub : M.sub B.val β.val := by
    intro z zB
    let z' : (V).obj := ⟨z,v.trans h.1.1 (at_top _ _) _ B.property _ zB⟩
    exact t.bounded z' zB
  exact ⟨α,X,R,β,f,B,T,g,t,αk,βk,sub,fun z zB => h.1.1.1 _ βk _ (sub _ zB),
    sharp_marked_actual_packet_in t⟩

/-- The literal original marked packet recovers the same arbitrary
parameter on the very same tape fields even in the rank interpretation. -/
theorem sharp_actual_rank_root_code_unique
    {α X R β f B T g x T' g' x' : (V).obj}
    (a : Marked V α X R β f B T g x) (b : Marked V α X R β f B T' g' x') :
    x = x' ∧ T = T' ∧ g = g' :=
  sharp_marked_tape_unique a b

end IU13B2.Dyadic.InternalTree.Loom
