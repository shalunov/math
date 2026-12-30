import SharpActualEMTicketConstants
import SharpActualEMTicketOrderPrelude
import SharpActualEMTicketR3Coherence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

theorem sharp_em_ticket_wellorder_def (V : ZFCModel.{0}) (X R : Nat) :
    V.D (fun s => SharpActualSetWellorder V (s X) (s R)) := by
  have d : V.D (fun s =>
      (∀ x, V.mem x (s X) → ¬ V.atPair (s R) x x) ∧
      (∀ x y z, V.mem x (s X) → V.mem y (s X) → V.mem z (s X) →
        V.atPair (s R) x y → V.atPair (s R) y z → V.atPair (s R) x z) ∧
      (∀ x y, V.mem x (s X) → V.mem y (s X) →
        x = y ∨ V.atPair (s R) x y ∨ V.atPair (s R) y x) ∧
      ∀ Y, V.sub Y (s X) → (∃ x, V.mem x Y) →
        ∃ x, V.mem x Y ∧ ∀ y, V.mem y Y → x = y ∨ V.atPair (s R) x y) := by int16410
  apply d.congr
  exact fun _ => ⟨fun ⟨i,t,l,m⟩ => ⟨i,t,l,m⟩,fun h => ⟨h.irrefl,h.trans,h.linear,h.least⟩⟩

theorem sharp_em_ticket_surjection_def (V : ZFCModel.{0}) (f X Y : Nat) :
    V.D (fun s => V.Map (s f) (s X) (s Y) ∧ V.Onto (s f) (s X) (s Y)) := by
  have d : V.D (fun s => V.Map (s f) (s X) (s Y) ∧
      ∀ y, V.mem y (s Y) → ∃ x, V.mem x (s X) ∧ V.atPair (s f) x y) := by
    apply D.both (D.graph V f X Y)
    int16410
  apply d.congr
  refine fun s => and_congr_right fun fm => ?_
  constructor
  · intro h y hy
    obtain ⟨x,hx,xy⟩ := h _ hy
    exact ⟨x,hx,map_at fm xy⟩
  · intro h y hy
    obtain ⟨x,hx,xy⟩ := h _ hy
    exact ⟨x,hx,xy ▸ (fm.2 _ hx).2⟩

/-- Read the applications of the least-ticket map only on its domain.
Both pullback and successor include the set-theoretic graph restriction. -/
theorem sharp_em_ticket_step_def (V : ZFCModel.{0}) (U W R B Eval P K Q S : Nat) :
    V.D (fun s => SharpEMTicketStep V (s U) (s W) (s R) (s B) (s Eval) (s P) (s K) (s Q) (s S)) := by
  have d : V.D (fun s =>
      (V.Map (s K) (s W) (s B) ∧ V.InjOn (s K) (s W)) ∧
      (∀ x i, V.atPair (s K) x i ↔ V.mem x (s W) ∧ V.mem i (s B) ∧
        sharpCanonicalTicket V (s B) (s P) (s Eval) x i) ∧
      SharpActualSetWellorder V (s W) (s Q) ∧
      V.Rel (s W) (s W) (s Q) (fun x y => ∃ i j,
        V.atPair (s K) x i ∧ V.atPair (s K) y j ∧ V.atPair (s P) i j) ∧
      SharpActualSetWellorder V (s W) (s S) ∧
      V.Rel (s W) (s W) (s S) (sharpPriorFirst V (s U) (s R) (s Q))) := by
    apply D.both (D.injection V K W B)
    apply D.both
    · apply D.every
      apply D.every
      exact (D.atPair V (K+2) 1 0).iff ((D.atom V 1 (W+2)).both
        ((D.atom V 0 (B+2)).both (sharp_canonical_ticket_def V (B+2) (P+2) (Eval+2) 1 0)))
    apply D.both (sharp_em_ticket_wellorder_def V W Q)
    apply D.both
    · unfold Rel
      int16410
    apply D.both (sharp_em_ticket_wellorder_def V W S)
    unfold Rel sharpPriorFirst
    int16410
  apply d.congr
  intro s
  constructor
  · rintro ⟨⟨km,kinj⟩,least,qw,pull,sw,final⟩
    refine ⟨km,kinj,least,qw,⟨pull.1,fun x y xw yw => (pull.2 _ _ xw yw).trans ?_⟩,sw,final⟩
    constructor
    · rintro ⟨i,j,xi,yj,ij⟩
      rw [map_at km xi,map_at km yj]
      exact ij
    · exact fun h => ⟨_,_,(km.2 _ xw).2,(km.2 _ yw).2,h⟩
  · intro h
    refine ⟨⟨h.map,h.inj⟩,h.least,h.pulled,⟨h.pull.1,fun x y xw yw =>
      (h.pull.2 _ _ xw yw).trans ?_⟩,h.order,h.final⟩
    constructor
    · exact fun e => ⟨_,_,(h.map.2 _ xw).2,(h.map.2 _ yw).2,e⟩
    · rintro ⟨i,j,xi,yj,ij⟩
      rw [map_at h.map xi,map_at h.map yj]
      exact ij

/-- A first-order test for the actual R3 comparison. The normalized
comparison uses the literal bound map, bit alphabet and tag count. -/
theorem sharp_em_ticket_order_def (V : ZFCModel.{0}) (B R Bound Local P : Nat) :
    V.D (fun s => SharpEMR3Order V (s B) (s R) (s Bound) (s Local) (s P)) := by
  have d : V.D (fun s => ∃ w z one two tags children,
      sharpEMTicketConstants V w z one two tags children ∧
      V.Map (s Bound) (s B) w ∧ SharpActualSetWellorder V (s B) (s P) ∧
      (∀ q b, V.atPair (s Bound) q b ↔ V.mem q (s B) ∧ V.mem b w ∧ sharpDefTicketBound V q b) ∧
      (∀ x y, V.atPair (s Local) x y ↔ V.mem x (s B) ∧ V.mem y (s B) ∧
        sharpTicketSameBoundLess V tags two one (s Bound) (s R) x y) ∧
      ∀ x y, V.atPair (s P) x y ↔ V.mem x (s B) ∧ V.mem y (s B) ∧
        ∃ i j, V.atPair (s Bound) x i ∧ V.atPair (s Bound) y j ∧
          (V.mem i j ∨ i = j ∧ V.atPair (s Local) x y)) := by
    repeat apply D.some
    apply D.both (sharp_em_ticket_constants_def V 5 4 3 2 1 0)
    apply D.both (D.graph V (Bound+6) (B+6) 5)
    apply D.both (sharp_em_ticket_wellorder_def V (B+6) (P+6))
    apply D.both
    · apply D.every
      apply D.every
      exact (D.atPair V (Bound+8) 1 0).iff ((D.atom V 1 (B+8)).both
        ((D.atom V 0 7).both (sharp_def_ticket_bound_def V 1 0)))
    apply D.both
    · apply D.every
      apply D.every
      exact (D.atPair V (Local+8) 1 0).iff ((D.atom V 1 (B+8)).both
        ((D.atom V 0 (B+8)).both (sharp_ticket_same_bound_less_def V 3 4 5 (Bound+8) (R+8) 1 0)))
    int16410
  apply d.congr
  intro s
  constructor
  · rintro ⟨_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,m,o,b,l,edge⟩
    refine ⟨m,o,b,l,fun x y => (edge x y).trans ?_⟩
    refine and_congr_right fun xb => and_congr_right fun yb => ?_
    constructor
    · rintro ⟨i,j,xi,yj,ij⟩
      rw [map_at m xi,map_at m yj]
      exact ij
    · exact fun e => ⟨_,_,(m.2 _ xb).2,(m.2 _ yb).2,e⟩
  · intro h
    refine ⟨_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h.map,h.order,h.bound,h.same,
      fun x y => (h.edge x y).trans ?_⟩
    refine and_congr_right fun xb => and_congr_right fun yb => ?_
    constructor
    · exact fun e => ⟨_,_,(h.map.2 _ xb).2,(h.map.2 _ yb).2,e⟩
    · rintro ⟨i,j,xi,yj,ij⟩
      rw [map_at h.map xi,map_at h.map yj]
      exact ij

/-- Only the code set, full environment and actual truth table occur
in the readout formula for ticket values from a fixed marked frame. -/
def sharpEMTicketRead (V : ZFCModel.{0}) (U C E T Eval : V.obj) : Prop :=
  ∀ i x, V.atPair Eval i x ↔ sharpDefTicketValueAt V V.omega V.empty
    (sharpTag V 8) (sharpChildrenTags V) C E T U i x

theorem sharp_em_ticket_read_exact {V : ZFCModel.{0}} {U A Eval : V.obj}
    (J : SharpTruthFrame V U A) :
    sharpEMTicketRead V U J.C J.E J.S Eval ↔
      ∀ i x, V.atPair Eval i x ↔ sharpDefTicketValue J i x :=
  forall_congr' fun i => forall_congr' fun x =>
    iff_congr Iff.rfl (sharp_def_ticket_value_at_exact J i x)

theorem sharp_em_ticket_read_def (V : ZFCModel.{0}) (U C E T Eval : Nat) :
    V.D (fun s => sharpEMTicketRead V (s U) (s C) (s E) (s T) (s Eval)) := by
  have d : V.D (fun s => ∃ w z one two tags children,
      sharpEMTicketConstants V w z one two tags children ∧
      ∀ i x, V.atPair (s Eval) i x ↔
        sharpDefTicketValueAt V w z tags children (s C) (s E) (s T) (s U) i x) := by
    repeat apply D.some
    apply D.both (sharp_em_ticket_constants_def V 5 4 3 2 1 0)
    apply D.every
    apply D.every
    exact (D.atPair V (Eval+8) 1 0).iff
      (sharp_def_ticket_value_at_def V 7 6 3 2 (C+8) (E+8) (T+8) (U+8) 1 0)
  apply d.congr
  intro s
  constructor
  · rintro ⟨_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h⟩
    exact h
  · exact fun h => ⟨_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h⟩

end IU13B2.Dyadic.InternalTree.Loom
