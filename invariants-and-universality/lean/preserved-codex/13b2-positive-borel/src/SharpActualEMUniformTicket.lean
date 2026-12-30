import SharpActualEMUniformFrame
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 44000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom.sharpEMUniform

-- The scope, normalization and comparison formulas follow the R3
-- declarations from SharpActualEMTicketOrderPrelude. All environments
-- below vary with V while the witnessing syntax is fixed.
theorem uni_assignment_agree_def (n a b : Nat) :
    sharpEMUniform (fun V s => sharpAssignmentAgree V (s n) (s a) (s b)) := by
  unfold sharpAssignmentAgree
  emUniformD

theorem uni_canonical_ticket_def (T R F x i : Nat) :
    sharpEMUniform (fun V s => sharpCanonicalTicket V (s T) (s R) (s F) (s x) (s i)) := by
  unfold sharpCanonicalTicket
  exact (sharpEMUniform.atPair F i x).both (sharpEMUniform.every ((sharpEMUniform.atom 0 (T+1)).imp
    ((sharpEMUniform.atPair (F+1) 0 (x+1)).imp ((sharpEMUniform.equal (i+1) 0).either (sharpEMUniform.atPair (R+1) (i+1) 0)))))

theorem uni_internal_lex_def (R n f g : Nat) :
    sharpEMUniform (fun V s => sharpInternalLex V (s R) (s n) (s f) (s g)) := by
  unfold sharpInternalLex
  apply sharpEMUniform.some
  apply sharpEMUniform.some
  apply sharpEMUniform.some
  exact (sharpEMUniform.atom 2 (n+3)).both ((uni_assignment_agree_def 2 (f+3) (g+3)).both
    ((sharpEMUniform.atPair (f+3) 2 1).both ((sharpEMUniform.atPair (g+3) 2 0).both (sharpEMUniform.atPair (R+3) 1 0))))

theorem uni_def_ticket_rows_def (R t u v : Nat) :
    sharpEMUniform (fun V s => sharpDefTicketRows V (s R) (s t) (s u) (s v)) := by
  unfold sharpDefTicketRows
  have q : sharpEMUniform (fun V s => ∃ p, p = V.ordered (s t) (s u) ∧ V.atPair (s R) p (s v)) :=
    sharpEMUniform.some ((sharpEMUniform.orderedEq 0 (t+1) (u+1)).both (sharpEMUniform.atPair (R+1) 0 (v+1)))
  exact sharpEMUniform.congr q (fun _ _ => ⟨fun ⟨_,e,h⟩ => e ▸ h,fun h => ⟨_,rfl,h⟩⟩)

theorem uni_def_ticket_shape_at_def (w b C i R r : Nat) :
    sharpEMUniform (fun V s => sharpDefTicketShapeAt V (s w) (s b) (s C) (s i) (s R) (s r)) := by
  unfold sharpDefTicketShapeAt
  repeat first | apply sharpEMUniform.some | apply sharpEMUniform.both | apply sharpEMUniform.orderedEq

theorem uni_def_ticket_scope_at_def
    (om tg ch code env u ticket e k a : Nat) :
    sharpEMUniform (fun V s => sharpDefTicketScopeAt V (s om) (s tg) (s ch) (s code) (s env)
      (s u) (s ticket) (s e) (s k) (s a)) := by
  unfold sharpDefTicketScopeAt sharpTagAt Sets.sub
  repeat first
    | apply uni_def_ticket_shape_at_def
    | apply uni_def_ticket_rows_def
    | apply uni_assignment_agree_def
    | apply sharpEMUniform.graph
    | apply sharpEMUniform.orderedEq
    | apply sharpEMUniform.atom
    | apply sharpEMUniform.atPair
    | apply sharpEMUniform.both
    | apply sharpEMUniform.iff
    | apply sharpEMUniform.imp
    | apply sharpEMUniform.some
    | apply sharpEMUniform.every

theorem uni_def_ticket_value_at_def
    (om em tg ch co en ts u tk x : Nat) :
    sharpEMUniform (fun V s => sharpDefTicketValueAt V (s om) (s em) (s tg) (s ch) (s co) (s en)
      (s ts) (s u) (s tk) (s x)) := by
  unfold sharpDefTicketValueAt sharpAssignmentPushAt
  repeat first
    | apply uni_def_ticket_shape_at_def
    | apply uni_def_ticket_scope_at_def
    | apply sharpEMUniform.orderedEq
    | apply sharpEMUniform.atom
    | apply sharpEMUniform.atPair
    | apply sharpEMUniform.succEq
    | apply sharpEMUniform.both
    | apply sharpEMUniform.iff
    | apply sharpEMUniform.imp
    | apply sharpEMUniform.some
    | apply sharpEMUniform.every

theorem uni_normalized_def_ticket_at_def (tag bit one b q code : Nat) :
    sharpEMUniform (fun V s => sharpNormalizedDefTicketAt V (s tag) (s bit) (s one) (s b) (s q) (s code)) := by
  unfold sharpNormalizedDefTicketAt Sets.sub
  repeat first
    | apply uni_def_ticket_shape_at_def
    | apply uni_def_ticket_rows_def
    | apply sharpEMUniform.graph
    | apply sharpEMUniform.orderedEq
    | apply sharpEMUniform.atom
    | apply sharpEMUniform.atPair
    | apply sharpEMUniform.both
    | apply sharpEMUniform.iff
    | apply sharpEMUniform.imp
    | apply sharpEMUniform.some
    | apply sharpEMUniform.every

theorem uni_internal_lex_by_def (n f g : Nat)
    (rel : ∀ V : ZFCModel.{0}, (Nat → V.obj) → V.obj → V.obj → Prop)
    (d : sharpEMUniform (fun V s => rel V (fun i => s (i+3)) (s 1) (s 0))) :
    sharpEMUniform (fun V s => sharpInternalLexBy V (s n) (rel V s) (s f) (s g)) := by
  unfold sharpInternalLexBy
  apply sharpEMUniform.some
  apply sharpEMUniform.some
  apply sharpEMUniform.some
  exact (sharpEMUniform.atom 2 (n+3)).both ((uni_assignment_agree_def 2 (f+3) (g+3)).both
    ((sharpEMUniform.atPair (f+3) 2 1).both ((sharpEMUniform.atPair (g+3) 2 0).both d)))


-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 674–719.
theorem uni_ticket_scope_less_def (b f g : Nat) :
    sharpEMUniform (fun V s => sharpTicketScopeLess V (s b) (s f) (s g)) :=
  uni_internal_lex_by_def b f g (fun V _ => V.mem) (sharpEMUniform.atom 1 0)

theorem uni_ticket_matrix_less_def (b f g : Nat) :
    sharpEMUniform (fun V s => sharpTicketMatrixLess V (s b) (s f) (s g)) :=
  uni_internal_lex_by_def b f g (fun V s => sharpTicketScopeLess V (s b))
    (uni_ticket_scope_less_def (b+3) 1 0)

theorem uni_ticket_syntax_less_def (tags b f g : Nat) :
    sharpEMUniform (fun V s => sharpTicketSyntaxLess V (s tags) (s b) (s f) (s g)) :=
  uni_internal_lex_by_def tags f g (fun V s => sharpTicketMatrixLess V (s b))
    (uni_ticket_matrix_less_def (b+3) 1 0)

theorem uni_ticket_code_less_def (tag b R x y : Nat) :
    sharpEMUniform (fun V s => sharpTicketCodeLess V (s tag) (s b) (s R) (s x) (s y)) := by
  unfold sharpTicketCodeLess
  repeat first
    | apply uni_ticket_scope_less_def
    | apply uni_ticket_syntax_less_def
    | apply uni_internal_lex_def
    | apply sharpEMUniform.some
    | apply sharpEMUniform.both
    | apply sharpEMUniform.either
    | apply sharpEMUniform.orderedEq
    | apply sharpEMUniform.atom
    | apply sharpEMUniform.equal

theorem uni_def_ticket_bound_def (q b : Nat) :
    sharpEMUniform (fun V s => sharpDefTicketBound V (s q) (s b)) := by
  have d : sharpEMUniform (fun V s => ∃ C i R r, sharpDefTicketShapeAt V (s q) (s b) C i R r) :=
    sharpEMUniform.some (sharpEMUniform.some (sharpEMUniform.some (sharpEMUniform.some (uni_def_ticket_shape_at_def (q+4) (b+4) 3 2 1 0))))
  exact sharpEMUniform.congr d (fun _ _ => ⟨fun ⟨C,i,R,r,p,q,d,ed,eq,ep,h⟩ => ⟨C,i,R,r,by simpa only [ep,eq,ed,sharpDefTicketObj] using h⟩,
    fun ⟨C,i,R,r,h⟩ => ⟨C,i,R,r,_,_,_,rfl,rfl,rfl,h⟩⟩)


-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 974–1063.
theorem uni_ticket_same_bound_less_def (tags bit one Bound R x y : Nat) :
    sharpEMUniform (fun V s => sharpTicketSameBoundLess V (s tags) (s bit) (s one) (s Bound) (s R) (s x) (s y)) := by
  unfold sharpTicketSameBoundLess
  repeat first
    | apply uni_normalized_def_ticket_at_def
    | apply uni_ticket_code_less_def
    | apply sharpEMUniform.some
    | apply sharpEMUniform.both
    | apply sharpEMUniform.atPair

theorem uni_em_ticket_wellorder_def (X R : Nat) :
    sharpEMUniform (fun V s => SharpActualSetWellorder V (s X) (s R)) := by
  have d : sharpEMUniform (fun V s =>
      (∀ x, V.mem x (s X) → ¬ V.atPair (s R) x x) ∧
      (∀ x y z, V.mem x (s X) → V.mem y (s X) → V.mem z (s X) →
        V.atPair (s R) x y → V.atPair (s R) y z → V.atPair (s R) x z) ∧
      (∀ x y, V.mem x (s X) → V.mem y (s X) →
        x = y ∨ V.atPair (s R) x y ∨ V.atPair (s R) y x) ∧
      ∀ Y, V.sub Y (s X) → (∃ x, V.mem x Y) →
        ∃ x, V.mem x Y ∧ ∀ y, V.mem y Y → x = y ∨ V.atPair (s R) x y) := by emUniformD
  apply d.congr
  exact fun _ _ => ⟨fun ⟨i,t,l,m⟩ => ⟨i,t,l,m⟩,fun h => ⟨h.irrefl,h.trans,h.linear,h.least⟩⟩

theorem uni_em_ticket_surjection_def (f X Y : Nat) :
    sharpEMUniform (fun V s => V.Map (s f) (s X) (s Y) ∧ V.Onto (s f) (s X) (s Y)) := by
  have d : sharpEMUniform (fun V s => V.Map (s f) (s X) (s Y) ∧
      ∀ y, V.mem y (s Y) → ∃ x, V.mem x (s X) ∧ V.atPair (s f) x y) := by
    apply sharpEMUniform.both (sharpEMUniform.graph f X Y)
    emUniformD
  apply d.congr
  refine fun _ s => and_congr_right fun fm => ?_
  constructor
  · intro h y hy
    obtain ⟨x,hx,xy⟩ := h _ hy
    exact ⟨x,hx,map_at fm xy⟩
  · intro h y hy
    obtain ⟨x,hx,xy⟩ := h _ hy
    exact ⟨x,hx,xy ▸ (fm.2 _ hx).2⟩

/-- Read the applications of the least-ticket map only on its domain.
Both pullback and successor include the set-theoretic graph restriction. -/
theorem uni_em_ticket_step_def (U W R B Eval P K Q S : Nat) :
    sharpEMUniform (fun V s => SharpEMTicketStep V (s U) (s W) (s R) (s B) (s Eval) (s P) (s K) (s Q) (s S)) := by
  have d : sharpEMUniform (fun V s =>
      (V.Map (s K) (s W) (s B) ∧ V.InjOn (s K) (s W)) ∧
      (∀ x i, V.atPair (s K) x i ↔ V.mem x (s W) ∧ V.mem i (s B) ∧
        sharpCanonicalTicket V (s B) (s P) (s Eval) x i) ∧
      SharpActualSetWellorder V (s W) (s Q) ∧
      V.Rel (s W) (s W) (s Q) (fun x y => ∃ i j,
        V.atPair (s K) x i ∧ V.atPair (s K) y j ∧ V.atPair (s P) i j) ∧
      SharpActualSetWellorder V (s W) (s S) ∧
      V.Rel (s W) (s W) (s S) (sharpPriorFirst V (s U) (s R) (s Q))) := by
    apply sharpEMUniform.both (sharpEMUniform.injection K W B)
    apply sharpEMUniform.both
    · apply sharpEMUniform.every
      apply sharpEMUniform.every
      exact (sharpEMUniform.atPair (K+2) 1 0).iff ((sharpEMUniform.atom 1 (W+2)).both
        ((sharpEMUniform.atom 0 (B+2)).both (uni_canonical_ticket_def (B+2) (P+2) (Eval+2) 1 0)))
    apply sharpEMUniform.both (uni_em_ticket_wellorder_def W Q)
    apply sharpEMUniform.both
    · unfold Rel
      emUniformD
    apply sharpEMUniform.both (uni_em_ticket_wellorder_def W S)
    unfold Rel sharpPriorFirst
    emUniformD
  apply d.congr
  intro V s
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
theorem uni_em_ticket_order_def (B R Bound Local P : Nat) :
    sharpEMUniform (fun V s => SharpEMR3Order V (s B) (s R) (s Bound) (s Local) (s P)) := by
  have d : sharpEMUniform (fun V s => ∃ w z one two tags children,
      sharpEMTicketConstants V w z one two tags children ∧
      V.Map (s Bound) (s B) w ∧ SharpActualSetWellorder V (s B) (s P) ∧
      (∀ q b, V.atPair (s Bound) q b ↔ V.mem q (s B) ∧ V.mem b w ∧ sharpDefTicketBound V q b) ∧
      (∀ x y, V.atPair (s Local) x y ↔ V.mem x (s B) ∧ V.mem y (s B) ∧
        sharpTicketSameBoundLess V tags two one (s Bound) (s R) x y) ∧
      ∀ x y, V.atPair (s P) x y ↔ V.mem x (s B) ∧ V.mem y (s B) ∧
        ∃ i j, V.atPair (s Bound) x i ∧ V.atPair (s Bound) y j ∧
          (V.mem i j ∨ i = j ∧ V.atPair (s Local) x y)) := by
    repeat apply sharpEMUniform.some
    apply sharpEMUniform.both (uni_em_ticket_constants_def 5 4 3 2 1 0)
    apply sharpEMUniform.both (sharpEMUniform.graph (Bound+6) (B+6) 5)
    apply sharpEMUniform.both (uni_em_ticket_wellorder_def (B+6) (P+6))
    apply sharpEMUniform.both
    · apply sharpEMUniform.every
      apply sharpEMUniform.every
      exact (sharpEMUniform.atPair (Bound+8) 1 0).iff ((sharpEMUniform.atom 1 (B+8)).both
        ((sharpEMUniform.atom 0 7).both (uni_def_ticket_bound_def 1 0)))
    apply sharpEMUniform.both
    · apply sharpEMUniform.every
      apply sharpEMUniform.every
      exact (sharpEMUniform.atPair (Local+8) 1 0).iff ((sharpEMUniform.atom 1 (B+8)).both
        ((sharpEMUniform.atom 0 (B+8)).both (uni_ticket_same_bound_less_def 3 4 5 (Bound+8) (R+8) 1 0)))
    emUniformD
  apply d.congr
  intro V s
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

theorem uni_em_ticket_read_def (U C E T Eval : Nat) :
    sharpEMUniform (fun V s => sharpEMTicketRead V (s U) (s C) (s E) (s T) (s Eval)) := by
  have d : sharpEMUniform (fun V s => ∃ w z one two tags children,
      sharpEMTicketConstants V w z one two tags children ∧
      ∀ i x, V.atPair (s Eval) i x ↔
        sharpDefTicketValueAt V w z tags children (s C) (s E) (s T) (s U) i x) := by
    repeat apply sharpEMUniform.some
    apply sharpEMUniform.both (uni_em_ticket_constants_def 5 4 3 2 1 0)
    apply sharpEMUniform.every
    apply sharpEMUniform.every
    exact (sharpEMUniform.atPair (Eval+8) 1 0).iff
      (uni_def_ticket_value_at_def 7 6 3 2 (C+8) (E+8) (T+8) (U+8) 1 0)
  apply d.congr
  intro V s
  constructor
  · rintro ⟨_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h⟩
    exact h
  · exact fun h => ⟨_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,h⟩

/-- Quantify over three internal objects in place of the external
frame witness and use the literal truth table to read every ticket. -/
theorem uni_em_literal_ticket_bank_def (U A W R B Eval P : Nat) :
    sharpEMUniform (fun V s => SharpEMLiteralTicketBank V (s U) (s A) (s W) (s R) (s B) (s Eval) (s P)) := by
  have d : sharpEMUniform (fun V s =>
      (V.Map (s Eval) (s B) (s W) ∧ V.Onto (s Eval) (s B) (s W)) ∧
      (∃ C E T, sharpEMTicketFrame V (s A) (s U) C E T ∧ sharpEMTicketRead V (s U) C E T (s Eval)) ∧
      ∃ b l, SharpEMR3Order V (s B) (s R) b l (s P)) := by
    apply sharpEMUniform.both (uni_em_ticket_surjection_def Eval B W)
    apply sharpEMUniform.both
    · repeat apply sharpEMUniform.some
      exact (uni_em_ticket_frame_def (A+3) (U+3) 2 1 0).both
        (uni_em_ticket_read_def (U+3) 2 1 0 (Eval+3))
    · repeat apply sharpEMUniform.some
      exact uni_em_ticket_order_def (B+2) (R+2) 1 0 (P+2)
  apply d.congr
  intro V s
  constructor
  · rintro ⟨⟨m,o⟩,⟨C,E,T,⟨J,p,syn,env,rfl,rfl,rfl⟩,read⟩,ord⟩
    exact ⟨m,o,⟨J,p,syn,env,(sharp_em_ticket_read_exact J).mp read⟩,ord⟩
  · intro h
    obtain ⟨J,p,syn,env,read⟩ := h.literal
    exact ⟨⟨h.map,h.onto⟩,⟨J.C,J.E,J.S,⟨J,p,syn,env,rfl,rfl,rfl⟩,
      (sharp_em_ticket_read_exact J).mpr read⟩,h.compare⟩

/-- The exact nominal successor including the bank, least-ticket map,
pullback, and prior-first order is definable in pure membership. -/
theorem uni_em_successor_def (A U R W S : Nat) :
    sharpEMUniform (fun V s => sharpEMSuccessor V (s A) (s U) (s R) (s W) (s S)) := by
  unfold sharpEMSuccessor
  repeat apply sharpEMUniform.some
  exact (uni_em_literal_ticket_bank_def (U+5) (A+5) (W+5) (R+5) 4 3 2).both
    (uni_em_ticket_step_def (U+5) (W+5) (R+5) 4 3 2 1 0 (S+5))


end IU13B2.Dyadic.InternalTree.Loom.sharpEMUniform
