import SharpActualEMTicketPrelude
import SharpActualEMSelectorHull

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- The complete successor computation. K chooses a least ticket for each
value, Q compares those tickets, and S keeps the old order ahead of the
new elements. Both relations are actual subsets of W × W. -/
structure SharpEMTicketStep (V : ZFCModel.{0}) (U W R B Eval P K Q S : V.obj) : Prop where
  map : V.Map K W B
  inj : V.InjOn K W
  least : ∀ x i, V.atPair K x i ↔ V.mem x W ∧ V.mem i B ∧ sharpCanonicalTicket V B P Eval x i
  pulled : SharpActualSetWellorder V W Q
  pull : V.Rel W W Q (fun x y => V.atPair P (V.app K x) (V.app K y))
  order : SharpActualSetWellorder V W S
  final : V.Rel W W S (sharpPriorFirst V U R Q)

variable {U U' W W' R R' B B' Eval Eval' P P' K K' Q Q' S S' : V.obj}

/-- A relation that is known only by its edges could also contain
non-pairs. Restrict it before asserting equality of the underlying sets. -/
theorem sharp_actual_em_clean_order {X O : V.obj} (order : SharpActualSetWellorder V X O) :
    ∃ L, SharpActualSetWellorder V X L ∧ V.Rel X X L (V.atPair O) := by
  obtain ⟨L,r⟩ := V.relate X X (V.env O)
    (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  change V.Rel X X L (V.atPair O) at r
  refine ⟨L,⟨?_,?_,?_,?_⟩,r⟩
  · intro x xx h
    exact order.irrefl _ xx ((r.2 _ _ xx xx).mp h)
  · intro x y z xx yx zx xy yz
    exact (r.2 _ _ xx zx).mpr (order.trans _ _ _ xx yx zx
      ((r.2 _ _ xx yx).mp xy) ((r.2 _ _ yx zx).mp yz))
  · intro x y xx yx
    rcases order.linear _ _ xx yx with e|xy|yx'
    · exact .inl e
    · exact .inr (.inl ((r.2 _ _ xx yx).mpr xy))
    · exact .inr (.inr ((r.2 _ _ yx xx).mpr yx'))
  · intro Y sub ne
    obtain ⟨x,xy,least⟩ := order.least Y sub ne
    exact ⟨x,xy,fun y yy => (least y yy).elim Or.inl
      (fun h => .inr ((r.2 _ _ (sub _ xy) (sub _ yy)).mpr h))⟩

private theorem ticketMapExt {X Y Y' F F' : V.obj}
    (fm : V.Map F X Y) (fm' : V.Map F' X Y')
    (same : ∀ x i, V.atPair F x i ↔ V.atPair F' x i) : F = F' := by
  apply V.laws.ext
  intro p
  constructor
  · intro h
    obtain ⟨x,xx,rfl⟩ := fm.1 _ h
    exact (same _ _).mp (fm.2 _ xx).2
  · intro h
    obtain ⟨x,xx,rfl⟩ := fm'.1 _ h
    exact (same _ _).mpr (fm'.2 _ xx).2

private theorem ticketRelExt {X Y F F' : V.obj} {f g : V.obj → V.obj → Prop}
    (r : V.Rel X Y F f) (r' : V.Rel X Y F' g)
    (same : ∀ x y, V.mem x X → V.mem y Y → (V.atPair F x y ↔ V.atPair F' x y)) :
    F = F' := by
  apply V.laws.ext
  intro p
  constructor
  · intro h
    obtain ⟨x,y,xx,yy,rfl⟩ := r.1 _ h
    exact (same _ _ xx yy).mp h
  · intro h
    obtain ⟨x,y,xx,yy,rfl⟩ := r'.1 _ h
    exact (same _ _ xx yy).mpr h

theorem sharp_actual_em_wellorder_minima (wo : SharpActualSetWellorder V W S) :
    sharpEMMinima V W S :=
  ⟨fun x y xw yw xy yx => wo.irrefl x xw (wo.trans x y x xw yw xw xy yx),wo.least⟩

/-- The reverse value relation is a genuine graph of candidate tickets.
Every value has a row in the domain W, and the existing choice predicate
certifies precisely K, using the specified ticket order P. -/
theorem sharp_actual_em_ticket_choice
    (step : SharpEMTicketStep V U W R B Eval P K Q S) :
    ∃ J, V.Rel W B J (fun x i => V.atPair Eval i x) ∧ SharpEMChoice V W B P J W K := by
  obtain ⟨J,r⟩ := V.relate W B (V.env Eval)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  change V.Rel W B J (fun x i => V.atPair Eval i x) at r
  refine ⟨J,r,step.map,?_,?_⟩
  · intro x
    refine ⟨fun xw => ?_,And.left⟩
    obtain ⟨kb,kx⟩ := step.map.2 x xw
    exact ⟨xw,_,kb,(r.2 _ _ xw kb).mpr ((step.least _ _).mp kx).2.2.1⟩
  · intro x i
    rw [step.least]
    refine and_congr_right fun xw => and_congr_right fun ib => ?_
    unfold sharpCanonicalTicket
    exact and_congr (r.2 _ _ xw ib).symm (forall_congr' fun j =>
      imp_congr_right fun jb => imp_congr (r.2 _ _ xw jb).symm Iff.rfl)

/-- Construct the three actual graphs from the exact surjective bank.
This uses the nominal least-ticket, pullback, and prior-first theorems.
The independently selected least-ticket maps are identified by their
full graph specifications before transferring injectivity. -/
theorem sharp_actual_em_ticket_step (sub : V.sub U W)
    (old : SharpActualSetWellorder V U R) (tickets : SharpActualSetWellorder V B P)
    (em : V.Map Eval B W) (eo : V.Onto Eval B W) :
    ∃ K Q S, SharpEMTicketStep V U W R B Eval P K Q S := by
  have cover (x : V.obj) (xw : V.mem x W) : ∃ i, V.mem i B ∧ V.atPair Eval i x := by
    obtain ⟨i,ib,e⟩ := eo _ xw
    exact ⟨i,ib,e ▸ (em.2 _ ib).2⟩
  obtain ⟨K₀,m₀,inj,least₀⟩ := sharp_actual_least_ticket_map tickets em cover
  obtain ⟨Q₀,K,wo₀,m,least,pull₀⟩ := sharp_actual_ticket_pullback_wellorder tickets em cover
  have eq : K₀ = K := ticketMapExt m₀ m (fun x i => (least₀ _ _).trans (least _ _).symm)
  subst K₀
  obtain ⟨Q,wo,q⟩ := sharp_actual_em_clean_order wo₀
  obtain ⟨S₀,order₀,final₀⟩ := sharp_actual_prior_first_wellorder sub old wo
  obtain ⟨S,order,s⟩ := sharp_actual_em_clean_order order₀
  refine ⟨K,Q,S,m,inj,least,wo,⟨q.1,?_⟩,order,⟨s.1,?_⟩⟩
  · intro x y xw yw
    exact (q.2 _ _ xw yw).trans ((pull₀ x y).trans
      ⟨fun h => h.2.2,fun h => ⟨xw,yw,h⟩⟩)
  · intro x y xw yw
    exact (s.2 _ _ xw yw).trans ((final₀ x y).trans
      ⟨fun h => h.2.2,fun h => ⟨xw,yw,h⟩⟩)

/-- Expose the exact old order, initiality of the old level, and the
least-ticket comparison on the complement. -/
theorem sharp_actual_em_ticket_strata (sub : V.sub U W)
    (step : SharpEMTicketStep V U W R B Eval P K Q S) :
    (∀ x y, V.mem x U → V.mem y U → (V.atPair S x y ↔ V.atPair R x y)) ∧
    (∀ x y, V.mem x U → V.mem y W → ¬ V.mem y U → V.atPair S x y) ∧
    ∀ x y, V.mem x W → V.mem y W → ¬ V.mem x U → ¬ V.mem y U →
      (V.atPair S x y ↔ V.atPair P (V.app K x) (V.app K y)) := by
  refine ⟨?_,?_,?_⟩
  · intro x y xu yu
    rw [step.final.2 _ _ (sub _ xu) (sub _ yu)]
    simp [sharpPriorFirst,xu,yu]
  · intro x y xu yw yn
    exact (step.final.2 _ _ (sub _ xu) yw).mpr (.inl ⟨xu,yn⟩)
  · intro x y xw yw xn yn
    rw [step.final.2 _ _ xw yw]
    simp only [sharpPriorFirst,xn,yn,step.pull.2 _ _ xw yw]
    simp

/-- Agreement on the actual ticket bank and its value and order edges
suffices for pointwise agreement of the least-ticket tests. There is no
claim about the orders on operands outside the corresponding carrier. -/
theorem sharp_actual_em_ticket_test
    (bank : ∀ i, V.mem i B ↔ V.mem i B')
    (values : ∀ i x, V.mem i B → V.mem x W → (V.atPair Eval i x ↔ V.atPair Eval' i x))
    (compare : ∀ i j, V.mem i B → V.mem j B → (V.atPair P i j ↔ V.atPair P' i j))
    {i x : V.obj} (ib : V.mem i B) (xw : V.mem x W) :
    sharpCanonicalTicket V B P Eval x i ↔ sharpCanonicalTicket V B' P' Eval' x i := by
  unfold sharpCanonicalTicket
  refine and_congr (values _ _ ib xw) (forall_congr' fun j => ?_)
  constructor
  · intro h jb' e'
    have jb := (bank _).mpr jb'
    exact (h jb ((values _ _ jb xw).mpr e')).elim Or.inl
      (fun lt => .inr ((compare _ _ ib jb).mp lt))
  · intro h jb e
    exact (h ((bank _).mp jb) ((values _ _ jb xw).mp e)).elim Or.inl
      (fun lt => .inr ((compare _ _ ib jb).mpr lt))

/-- Compute the graph comparison before using set extensionality.
P and R need only agree on their actual domains. -/
theorem sharp_actual_em_ticket_edges
    (left : SharpEMTicketStep V U W R B Eval P K Q S)
    (right : SharpEMTicketStep V U W R' B' Eval' P' K' Q' S')
    (bank : ∀ i, V.mem i B ↔ V.mem i B')
    (values : ∀ i x, V.mem i B → V.mem x W → (V.atPair Eval i x ↔ V.atPair Eval' i x))
    (compare : ∀ i j, V.mem i B → V.mem j B → (V.atPair P i j ↔ V.atPair P' i j))
    (prior : ∀ x y, V.mem x U → V.mem y U → (V.atPair R x y ↔ V.atPair R' x y)) :
    (∀ x i, V.atPair K x i ↔ V.atPair K' x i) ∧
    (∀ x, V.mem x W → V.app K x = V.app K' x) ∧
    (∀ x y, V.mem x W → V.mem y W → (V.atPair Q x y ↔ V.atPair Q' x y)) ∧
    ∀ x y, V.mem x W → V.mem y W → (V.atPair S x y ↔ V.atPair S' x y) := by
  have edge (x i : V.obj) : V.atPair K x i ↔ V.atPair K' x i := by
    rw [left.least,right.least]
    refine and_congr_right fun xw => ?_
    constructor
    · rintro ⟨ib,h⟩
      exact ⟨(bank _).mp ib,(sharp_actual_em_ticket_test bank values compare ib xw).mp h⟩
    · rintro ⟨ib',h⟩
      have ib := (bank _).mpr ib'
      exact ⟨ib,(sharp_actual_em_ticket_test bank values compare ib xw).mpr h⟩
  have eq (x : V.obj) (xw : V.mem x W) : V.app K x = V.app K' x :=
    map_at left.map ((edge _ _).mpr (right.map.2 _ xw).2)
  have pull (x y : V.obj) (xw : V.mem x W) (yw : V.mem y W) :
      V.atPair Q x y ↔ V.atPair Q' x y := by
    rw [left.pull.2 _ _ xw yw,right.pull.2 _ _ xw yw]
    change V.atPair P (V.app K x) (V.app K y) ↔ V.atPair P' (V.app K' x) (V.app K' y)
    rw [← eq x xw,← eq y yw]
    exact compare _ _ (left.map.2 _ xw).1 (left.map.2 _ yw).1
  refine ⟨edge,eq,pull,fun x y xw yw => ?_⟩
  rw [left.final.2 _ _ xw yw,right.final.2 _ _ xw yw]
  unfold sharpPriorFirst
  refine or_congr Iff.rfl (or_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl (pull x y xw yw))))
  exact and_congr_right fun xu => and_congr_right fun yu => prior _ _ xu yu

/-- The independently constructed outputs coincide as sets, even if the
input orders contain different extraneous objects. -/
theorem sharp_actual_em_ticket_coherence
    (left : SharpEMTicketStep V U W R B Eval P K Q S)
    (right : SharpEMTicketStep V U W R' B' Eval' P' K' Q' S')
    (bank : ∀ i, V.mem i B ↔ V.mem i B')
    (values : ∀ i x, V.mem i B → V.mem x W → (V.atPair Eval i x ↔ V.atPair Eval' i x))
    (compare : ∀ i j, V.mem i B → V.mem j B → (V.atPair P i j ↔ V.atPair P' i j))
    (prior : ∀ x y, V.mem x U → V.mem y U → (V.atPair R x y ↔ V.atPair R' x y)) :
    K = K' ∧ Q = Q' ∧ S = S' := by
  obtain ⟨edge,_,pull,final⟩ := sharp_actual_em_ticket_edges left right bank values compare prior
  exact ⟨ticketMapExt left.map right.map edge,ticketRelExt left.pull right.pull pull,
    ticketRelExt left.final right.final final⟩

/-- For a fixed bank the old-first successor order, the intermediate
pullback, and the least-ticket graph are unique.  The choice certificate
uses the reverse relation of the given Eval, on all of W. -/
theorem sharp_actual_em_ticket_unique (sub : V.sub U W)
    (old : SharpActualSetWellorder V U R) (tickets : SharpActualSetWellorder V B P)
    (em : V.Map Eval B W) (eo : V.Onto Eval B W) :
    ∃ K Q S J, SharpEMTicketStep V U W R B Eval P K Q S ∧
      V.Rel W B J (fun x i => V.atPair Eval i x) ∧ SharpEMChoice V W B P J W K ∧
      sharpEMMinima V W S ∧
      ∀ K' Q' S', SharpEMTicketStep V U W R B Eval P K' Q' S' →
        K' = K ∧ Q' = Q ∧ S' = S := by
  obtain ⟨K,Q,S,step⟩ := sharp_actual_em_ticket_step sub old tickets em eo
  obtain ⟨J,r,choice⟩ := sharp_actual_em_ticket_choice step
  refine ⟨K,Q,S,J,step,r,choice,sharp_actual_em_wellorder_minima step.order,?_⟩
  intro K' Q' S' other
  exact sharp_actual_em_ticket_coherence other step (fun _ => Iff.rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)

/-- For true onto value maps, agreement on the global ticket-value
predicate itself recovers both carriers and the actual evaluation graph. -/
theorem sharp_actual_em_ticket_bank_ext
    (em : V.Map Eval B W) (eo : V.Onto Eval B W)
    (em' : V.Map Eval' B' W') (eo' : V.Onto Eval' B' W')
    (same : ∀ i x, V.atPair Eval i x ↔ V.atPair Eval' i x) :
    B = B' ∧ W = W' ∧ Eval = Eval' := by
  have dom : B = B' := by
    apply V.laws.ext
    intro i
    exact ⟨fun ib => (pair_domain em' ((same _ _).mp (em.2 _ ib).2)).1,
      fun ib => (pair_domain em ((same _ _).mpr (em'.2 _ ib).2)).1⟩
  subst B'
  have ran : W = W' := by
    apply V.laws.ext
    intro x
    constructor
    · intro xw
      obtain ⟨i,ib,rfl⟩ := eo _ xw
      exact (pair_domain em' ((same _ _).mp (em.2 _ ib).2)).2
    · intro xw
      obtain ⟨i,ib,rfl⟩ := eo' _ xw
      exact (pair_domain em ((same _ _).mpr (em'.2 _ ib).2)).2
  exact ⟨rfl,ran,ticketMapExt em em' same⟩

/-- Two exact banks can be presented by distinct predicates and carriers.
Pointwise equivalence of the two predicates implies equality of the
actual bank, value set, evaluation, least tickets, and the two orders.
The order comparison hypothesis is needed only on the real bank. -/
theorem sharp_actual_em_exact_ticket_banks
    (left : SharpEMTicketStep V U W R B Eval P K Q S)
    (right : SharpEMTicketStep V U W' R' B' Eval' P' K' Q' S')
    (em : V.Map Eval B W) (eo : V.Onto Eval B W)
    (em' : V.Map Eval' B' W') (eo' : V.Onto Eval' B' W')
    {value value' : V.obj → V.obj → Prop}
    (read : ∀ i x, V.atPair Eval i x ↔ value i x)
    (read' : ∀ i x, V.atPair Eval' i x ↔ value' i x)
    (agree : ∀ i x, value i x ↔ value' i x)
    (compare : ∀ i j, V.mem i B → V.mem j B → (V.atPair P i j ↔ V.atPair P' i j))
    (prior : ∀ x y, V.mem x U → V.mem y U → (V.atPair R x y ↔ V.atPair R' x y)) :
    B = B' ∧ W = W' ∧ Eval = Eval' ∧ K = K' ∧ Q = Q' ∧ S = S' := by
  have same (i x : V.obj) := (read i x).trans ((agree i x).trans (read' i x).symm)
  obtain ⟨rfl,rfl,rfl⟩ := sharp_actual_em_ticket_bank_ext em eo em' eo' same
  exact ⟨rfl,rfl,rfl,sharp_actual_em_ticket_coherence left right (fun _ => Iff.rfl)
    (fun _ _ _ _ => Iff.rfl) compare prior⟩

end IU13B2.Dyadic.InternalTree.Loom
