import SharpActualEMRegisterCollapse
import SharpActualEMTicketHistories
import SharpActualEMInitialOrders
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {U A O E D I S R W P Plus U' O' E' D' I' S' R' W' P' Plus' : V.obj}
  {N M Fix Codes Words Codes' Words' Default X X' : V.obj}

theorem sharp_actual_em_choice_order_ext
    (choice : SharpEMChoice V D U O R P Plus)
    (edge : ∀ x y, V.mem x U → V.mem y U → (V.atPair O x y ↔ V.atPair O' x y)) :
    SharpEMChoice V D U O' R P Plus := by
  refine ⟨choice.map,choice.dom,fun i x => ?_⟩
  rw [choice.graph]
  refine and_congr Iff.rfl (and_congr_right fun xu => and_congr Iff.rfl ?_)
  exact forall_congr' fun y => forall_congr' fun yu =>
    imp_congr_right fun _ => or_congr Iff.rfl (edge _ _ xu yu)

/-- Lift the *same* graph to an elementary larger level for tapes of
compiled ordinary instructions. Each quantified variable is internal. -/
theorem sharp_actual_em_register_lift
    (old : SharpEMReads G U A E D I S R W)
    (new : SharpEMReads G U' A E' D' I' S' R' W')
    (left : SharpEMChoice V D U O R P Plus)
    (right : SharpEMChoice V D' U' O' R' P' Plus')
    (sub : V.sub U U')
    (edge : ∀ x y, V.mem x U → V.mem y U → (V.atPair O x y ↔ V.atPair O' x y))
    (prior : ∀ x y, V.mem x U → V.mem y U' → ¬ V.mem y U → V.atPair O' x y)
    (elem : ∀ v : Nat → V.obj, (∀ n, V.mem (v n) U) → ∀ p : Formula,
      sharpClassSat V.mem (fun x => V.mem x U) v p ↔ sharpClassSat V.mem (fun x => V.mem x U') v p)
    (cert : ∀ i, V.mem i N → ∃ p, SharpEMOrdinaryCode G p (V.app Codes i))
    (run : SharpEMRegisterRun V N U Fix Codes Words P Plus Default X) :
    SharpEMRegisterRun V N U' Fix Codes Words P' Plus' Default X := by
  refine ⟨⟨run.map.1,fun i hi => ⟨sub _ (run.map.2 _ hi).1,(run.map.2 _ hi).2⟩⟩,?_⟩
  intro i hi
  obtain ⟨a,am,mov,lit,value⟩ := run.step i hi
  obtain ⟨p,cd⟩ := cert i hi
  obtain ⟨dom,app,_⟩ := sharp_actual_em_initial_selector old new
    (sharp_actual_em_choice_order_ext left edge) right sub prior elem cd am
  refine ⟨a,sharp_em_map_widen am sub,mov,lit,?_⟩
  rcases value with ⟨h,e⟩|⟨h,e⟩
  · exact .inl ⟨dom.mp h,(app _).mp e⟩
  · exact .inr ⟨fun g => h (dom.mpr g),e⟩

variable {a b F H F' H' : V.obj}

/-- Independent R3 histories, literal tables and register histories.
Only the small instructions must be compiled ordinary formulas. -/
theorem sharp_actual_em_register_caps
    (oa : V.Ordinal a) (ob : V.Ordinal b) (le : V.mem a (V.succ b))
    (ha : SharpEMTicketHistory V A a F H) (hb : SharpEMTicketHistory V A b F' H')
    (old : SharpEMReads G (V.app F a) A E D I S R W)
    (new : SharpEMReads G (V.app F' b) A E' D' I' S' R' W')
    (left : SharpEMChoice V D (V.app F a) (V.app H a) R P Plus)
    (right : SharpEMChoice V D' (V.app F' b) (V.app H' b) R' P' Plus')
    (elem : ∀ v : Nat → V.obj, (∀ n, V.mem (v n) (V.app F a)) → ∀ p : Formula,
      sharpClassSat V.mem (fun x => V.mem x (V.app F a)) v p ↔
      sharpClassSat V.mem (fun x => V.mem x (V.app F' b)) v p)
    (on : V.Ordinal N) (nm : V.sub N M)
    (cc : ∀ i, V.mem i N → V.app Codes i = V.app Codes' i)
    (ww : ∀ i, V.mem i N → V.app Words i = V.app Words' i)
    (cert : ∀ i, V.mem i N → ∃ p, SharpEMOrdinaryCode G p (V.app Codes i))
    (legal : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Fix ∧ V.Map (V.app Words i) V.omega K)
    (run : SharpEMRegisterRun V N (V.app F a) Fix Codes Words P Plus Default X)
    (next : SharpEMRegisterRun V M (V.app F' b) Fix Codes' Words' P' Plus' Default X') :
    ∀ i, V.mem i N → V.app X i = V.app X' i := by
  obtain ⟨_,_,sub,edge,_,prior⟩ := sharp_actual_em_ticket_cap_consistency oa ob ha hb a
    ((V.mem_succ _ _).mpr (.inr rfl)) le
  have lift := sharp_actual_em_register_lift old new left right sub edge prior elem cert run
  refine sharp_actual_em_common_registers new new right right (fun _ _ _ _ => Iff.rfl)
    lift next on (fun _ h => h) nm ?_ ww legal
  intro i hi
  obtain ⟨_,cd⟩ := cert i hi
  exact ⟨sharp_actual_em_ordinary_valid cd,cc i hi⟩

end IU13B2.Dyadic.InternalTree.Loom
