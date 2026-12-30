import SharpActualEMCanonicalHistory
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A a b U O W R : V.obj}

def sharpEMCanonicalAt (V : ZFCModel.{0}) (A a U O : V.obj) : Prop :=
  ∃ F H, SharpEMTicketHistory V A a F H ∧ V.app F a = U ∧ V.app H a = O ∧ V.Rel U U O (V.atPair O)

theorem sharp_actual_em_canonical_at (oa : V.Ordinal a)
    (level : relativeLast V (sharpMarkedDefBase V A) a U) :
    ∃ O, sharpEMCanonicalAt V A a U O ∧ sharpEMMinima V U O := by
  obtain ⟨F,levels,last⟩ := level
  obtain ⟨_,H,_,ticket,state⟩ := sharp_actual_em_canonical_history_on oa levels
  obtain ⟨_,_,rfl,fm,_⟩ := levels
  have e := map_at fm last
  subst U
  have r := sharp_actual_em_order_state_read (state a ((V.mem_succ _ _).mpr (.inr rfl)))
  exact ⟨_,⟨F,H,ticket,rfl,rfl,(sharp_actual_em_order_read_irrefl r).1⟩,
    sharp_actual_em_ticket_cap_minima oa ticket⟩

theorem sharp_actual_em_canonical_unique (oa : V.Ordinal a)
    (left : sharpEMCanonicalAt V A a U O) (right : sharpEMCanonicalAt V A a W R) :
    U = W ∧ O = R := by
  obtain ⟨F,H,t,rfl,rfl,r⟩ := left
  obtain ⟨G,I,u,rfl,rfl,s⟩ := right
  have ha : V.mem a (V.succ a) := (V.mem_succ _ _).mpr (.inr rfl)
  obtain ⟨e,edge⟩ := sharp_actual_em_ticket_history_coherent oa oa t u a ha ha
  refine ⟨e,V.laws.ext _ _ fun p => ⟨fun hp => ?_,fun hp => ?_⟩⟩
  · obtain ⟨x,y,_,_,rfl⟩ := r.1 _ hp
    exact (edge x y).mp hp
  · obtain ⟨x,y,_,_,rfl⟩ := s.1 _ hp
    exact (edge x y).mpr hp

theorem sharp_actual_em_canonical_prior (oa : V.Ordinal a) (ob : V.Ordinal b)
    (ab : V.mem a (V.succ b))
    (ca : sharpEMCanonicalAt V A a U O) (cb : sharpEMCanonicalAt V A b W R) :
    V.sub U W ∧ (∀ x y, V.mem x U → V.mem y U → (V.atPair O x y ↔ V.atPair R x y)) ∧
      ∀ x y, V.mem x U → V.mem y W → ¬ V.mem y U → V.atPair R x y := by
  obtain ⟨F,H,t,rfl,rfl,_⟩ := ca
  obtain ⟨G,I,u,rfl,rfl,_⟩ := cb
  obtain ⟨_,_,sub,edge,_,prior⟩ := sharp_actual_em_ticket_cap_consistency oa ob t u a
    ((V.mem_succ _ _).mpr (.inr rfl)) ab
  exact ⟨sub,edge,prior⟩

theorem sharp_actual_em_canonical_initial (ob : V.Ordinal b) (cb : sharpEMCanonicalAt V A b W R)
    (oa : V.Ordinal a) (ab : a = b ∨ V.mem a b)
    (level : relativeLast V (sharpMarkedDefBase V A) a U) :
    V.sub U W ∧ sharpEMMinima V U R ∧
      ∀ x y, V.mem x U → V.mem y W → ¬ V.mem y U → V.atPair R x y := by
  obtain ⟨O,ca,wo⟩ := sharp_actual_em_canonical_at oa level
  obtain ⟨sub,edge,prior⟩ := sharp_actual_em_canonical_prior oa ob ((V.mem_succ _ _).mpr ab.symm) ca cb
  refine ⟨sub,⟨?_,?_⟩,prior⟩
  · exact fun x y xu yu xy yx => wo.1 x y xu yu ((edge _ _ xu yu).mpr xy) ((edge _ _ yu xu).mpr yx)
  · intro X xu ne
    obtain ⟨x,hx,mn⟩ := wo.2 X xu ne
    exact ⟨x,hx,fun y hy => (mn y hy).imp id (edge _ _ (xu _ hx) (xu _ hy)).mp⟩
end IU13B2.Dyadic.InternalTree.Loom
