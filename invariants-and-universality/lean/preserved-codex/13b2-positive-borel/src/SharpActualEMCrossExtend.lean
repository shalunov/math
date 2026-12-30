import SharpActualEMCrossStep
import SharpActualEMCrossComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {A U W C E S D F T R B n m a b x y c d p : V.obj}

/-- Simultaneously extend both parameter alphabets by any set of pairs
described over the old alphabet. No internal enumeration of the descriptions
is needed, even for a nonstandard number of observed slots. -/
theorem sharp_actual_em_cross_extend (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A U C E S) (g : sharpEMTicketFrame V A W D F T)
    (old : ∃ x y, V.mem x U ∧ V.mem y W ∧ V.atPair R x y)
    (base : sharpEMCross V G.C U W S T R)
    (names : ∀ x y, V.mem x U → V.mem y W → V.atPair B x y → sharpEMCrossName V U W R x y) :
    sharpEMCross V G.C U W S T B := by
  exact sharp_actual_em_cross_complete G f g old
    (sharp_actual_em_cross_length base (fun _ => sharp_actual_em_cross_step G f g names))

/-- An old relation supplemented by common members of a set H. -/
def sharpEMCrossOver (V : ZFCModel.{0}) (C U W S T R H : V.obj) : Prop :=
  ∀ a b, V.Map a V.omega U → V.Map b V.omega W →
    (∀ h, V.mem h V.omega → V.atPair R (V.app a h) (V.app b h) ∨
      V.app a h = V.app b h ∧ V.mem (V.app a h) H) →
    ∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair T c b)

theorem sharp_actual_em_cross_over_graph (V : ZFCModel.{0}) (R H U W : V.obj) :
    ∃ L, V.Rel U W L (fun x y => V.atPair R x y ∨ x = y ∧ V.mem x H) :=
  V.relate U W (push R (V.env H))
    (fun s => V.atPair (s 2) (s 0) (s 1) ∨ s 0 = s 1 ∧ V.mem (s 0) (s 3)) (by int16410)

theorem sharp_actual_em_cross_over {L H : V.obj}
    (r : V.Rel U W L (fun x y => V.atPair R x y ∨ x = y ∧ V.mem x H)) :
    sharpEMCross V C U W S T L ↔ sharpEMCrossOver V C U W S T R H := by
  unfold sharpEMCross sharpEMCrossOver
  refine forall_congr' fun a => forall_congr' fun b => imp_congr_right fun am =>
    imp_congr_right fun bm => imp_congr ?_ Iff.rfl
  exact forall_congr' fun h => imp_congr_right fun hw =>
    r.2 _ _ (am.2 _ hw).1 (bm.2 _ hw).1

end IU13B2.Dyadic.InternalTree.Loom
