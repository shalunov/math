import SharpActualEMSuccessor
import SharpActualEMTicketHistoryOrders
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A a F H n X : V.obj}

/-- The three local equations in a ticket history. -/
def sharpEMOrderEquation (V : ZFCModel.{0}) (A F H n : V.obj) : Prop :=
  (∀ j, V.mem j n → n = V.succ j →
    (V.app F j = V.empty → ∀ x y, ¬ V.atPair (V.app H n) x y) ∧
    (V.app F j ≠ V.empty → sharpEMSuccessor V A (V.app F j) (V.app H j) (V.app F n) (V.app H n))) ∧
  ((¬ ∃ j, V.mem j n ∧ n = V.succ j) → ∀ x y, V.atPair (V.app H n) x y ↔
    ∃ j, V.mem j n ∧ V.mem x (V.app F j) ∧ V.mem y (V.app F j) ∧ V.atPair (V.app H j) x y)

theorem sharp_actual_em_ticket_equations
    (levels : relativeHistory V (sharpMarkedDefBase V A) a F)
    (orders : V.Map H (V.succ a) X)
    (law : ∀ i, V.mem i (V.succ a) → sharpEMOrderEquation V A F H i) :
    SharpEMTicketHistory V A a F H :=
  ⟨levels,⟨X,orders⟩,fun _ hi _ ji e => ((law _ hi).1 _ ji e).1,
    fun _ hi _ ji e => ((law _ hi).1 _ ji e).2,fun _ hi => (law _ hi).2⟩

theorem sharp_actual_em_map_segment {Y D B : V.obj} (m : V.Map Y D X) (s : V.sub B D) :
    ∃ Z, V.Map Z B X ∧ ∀ i, V.mem i B → V.app Z i = V.app Y i := by
  obtain ⟨Z,r⟩ := V.relate B X (V.env Y)
    (fun w => V.atPair (w 2) (w 0) (w 1)) (by int16410)
  change V.Rel B X Z (V.atPair Y) at r
  obtain ⟨zm,read⟩ := r.map (fun i ib =>
    ⟨_,(m.2 _ (s _ ib)).1,(m.2 _ (s _ ib)).2,fun _ _ h => (map_at m h).symm⟩)
  exact ⟨Z,zm,fun i ib => (map_at m (read i ib)).symm⟩

/-- A prefix satisfying the local rules has its own wellorder at the
endpoint. Beyond this endpoint nothing is required of the order graph. -/
theorem sharp_actual_em_ticket_segment_order
    (oa : V.Ordinal a) (na : V.mem n (V.succ a))
    (levels : relativeHistory V (sharpMarkedDefBase V A) a F)
    (orders : V.Map H (V.succ a) X)
    (law : ∀ i, V.mem i (V.succ n) → sharpEMOrderEquation V A F H i) :
    SharpActualSetWellorder V (V.app F n) (V.app H n) := by
  have sa := sharp_em_succ_ordinal oa
  have no := ord_mem sa na
  have sn := sharp_em_succ_ordinal no
  have sub : V.sub (V.succ n) (V.succ a) := fun i hi =>
    ((V.mem_succ _ _).mp hi).elim (sa.1 _ na _) (fun e => e.symm ▸ na)
  obtain ⟨L,hist⟩ := sharp_actual_marked_history_base V A n no
  have lf (i : V.obj) (hi : V.mem i (V.succ n)) : V.app L i = V.app F i :=
    relative_history_coherent no oa (fun U W Z h k => by
      obtain ⟨_,_,one⟩ := sharp_marked_def_base_exists_unique V A U
      exact (one W h).trans (one Z k).symm) hist levels i hi (sub _ hi)
  obtain ⟨K,km,kh⟩ := sharp_actual_em_map_segment orders sub
  have laws (i : V.obj) (hi : V.mem i (V.succ n)) : sharpEMOrderEquation V A L K i := by
    unfold sharpEMOrderEquation
    rw [lf _ hi,kh _ hi]
    constructor
    · intro j ji eq
      rw [lf _ (sn.1 _ hi _ ji),kh _ (sn.1 _ hi _ ji)]
      exact (law _ hi).1 j ji eq
    · intro lim x y
      rw [(law _ hi).2 lim]
      refine exists_congr fun j => and_congr_right fun ji => ?_
      rw [lf _ (sn.1 _ hi _ ji),kh _ (sn.1 _ hi _ ji)]
  have ticket := sharp_actual_em_ticket_equations hist km laws
  have nn : V.mem n (V.succ n) := (V.mem_succ _ _).mpr (.inr rfl)
  rw [← lf _ nn,← kh _ nn]
  exact sharp_actual_em_ticket_history_wellorder no ticket n nn
end IU13B2.Dyadic.InternalTree.Loom
