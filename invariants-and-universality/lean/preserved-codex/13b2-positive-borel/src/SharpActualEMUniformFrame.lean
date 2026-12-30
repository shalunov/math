import SharpActualEMUniformDef
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 44000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom.sharpEMUniform

theorem uni_em_ticket_zero_def (z : Nat) :
    sharpEMUniform (fun V s => s z = V.empty) := by
  have h : sharpEMUniform (fun V s => ∀ x, ¬ V.mem x (s z)) := by emUniformD
  exact h.congr fun V s => ⟨fun e => V.laws.ext _ _ fun x =>
    iff_of_false (e x) (V.laws.empty_spec x),fun e => by rw [e]; exact V.laws.empty_spec⟩

theorem uni_em_ticket_inductive_def (i : Nat) :
    sharpEMUniform (fun V s => V.inductiveSet (s i)) := by
  have d : sharpEMUniform (fun V s => (∃ z, z = V.empty ∧ V.mem z (s i)) ∧
      ∀ x y, V.mem x (s i) → y = V.succ x → V.mem y (s i)) := by
    apply sharpEMUniform.both
    · apply sharpEMUniform.some
      exact (uni_em_ticket_zero_def 0).both (sharpEMUniform.atom 0 (i+1))
    · repeat first | apply succEq | apply every | apply imp | apply atom
  apply d.congr
  intro V s
  constructor
  · rintro ⟨⟨_,rfl,z⟩,next⟩
    exact ⟨z,fun x h => next x _ h rfl⟩
  · rintro ⟨z,next⟩
    exact ⟨⟨_,rfl,z⟩,fun x y h e => e.symm ▸ next x h⟩

theorem uni_em_ticket_omega_def (i : Nat) :
    sharpEMUniform (fun V s => s i = V.omega) := by
  have h : sharpEMUniform (fun V s => V.inductiveSet (s i) ∧ ∀ x, V.inductiveSet x → V.sub (s i) x) := by
    apply sharpEMUniform.both (uni_em_ticket_inductive_def i)
    apply sharpEMUniform.every
    exact (uni_em_ticket_inductive_def 0).imp (sharpEMUniform.sub (i+1) 0)
  apply h.congr
  intro V s
  exact ⟨fun e => V.laws.ext _ _ fun x =>
    ⟨e.2 _ V.laws.infinity.1 x,V.laws.infinity.2 _ e.1 x⟩,fun e => by rw [e]; exact V.laws.infinity⟩

theorem uni_em_ticket_tag_def (n i : Nat) :
    sharpEMUniform (fun V s => s i = sharpTag V n) := by
  induction n generalizing i with
  | zero => exact uni_em_ticket_zero_def i
  | succ n ih =>
    have h : sharpEMUniform (fun V s => ∃ y, y = sharpTag V n ∧ s i = V.succ y) := by
      apply sharpEMUniform.some
      exact (ih 0).both (sharpEMUniform.succEq (i+1) 0)
    exact h.congr fun V s => ⟨fun ⟨_,e,f⟩ => by rw [e] at f; exact f,fun e => ⟨_,rfl,e⟩⟩


private theorem emTicketPairDef {x y : ∀ V : ZFCModel.{0}, V.obj}
    (hx : ∀ i, sharpEMUniform (fun V s => s i = x V))
    (hy : ∀ i, sharpEMUniform (fun V s => s i = y V)) :
    ∀ i, sharpEMUniform (fun V s => s i = V.pair (x V) (y V)) := by
  intro i
  have d : sharpEMUniform (fun V s => ∀ t, V.mem t (s i) ↔ t = x V ∨ t = y V) := by
    apply every
    exact (atom 0 (i+1)).iff ((hx 0).either (hy 0))
  exact d.congr fun V _ => ⟨fun h => V.laws.ext _ _ fun z => (h _).trans
    (V.laws.pair_spec _ _ z).symm,fun h => by rw [h]; exact V.laws.pair_spec _ _⟩

private theorem emTicketUnionDef {x : ∀ V : ZFCModel.{0}, V.obj}
    (hx : ∀ i, sharpEMUniform (fun V s => s i = x V)) :
    ∀ i, sharpEMUniform (fun V s => s i = V.sUnion (x V)) := by
  intro i
  have d : sharpEMUniform (fun V s => ∃ u, u = x V ∧ ∀ z, V.mem z (s i) ↔
      ∃ y, V.mem y u ∧ V.mem z y) := by
    apply some
    apply both (hx 0)
    emUniformD
  apply d.congr
  intro V s
  exact ⟨fun ⟨_,rfl,h⟩ => V.laws.ext _ _ fun z => (h z).trans
    (V.laws.union_spec _ _).symm,fun h => ⟨_,rfl,by rw [h]; exact V.laws.union_spec _⟩⟩

theorem uni_em_ticket_children_def (i : Nat) :
    sharpEMUniform (fun V s => s i = sharpChildrenTags V) := by
  have tag := uni_em_ticket_tag_def
  exact emTicketUnionDef (emTicketPairDef
    (emTicketPairDef (tag 5) (tag 6)) (emTicketPairDef (tag 7) (tag 7))) i

theorem uni_em_ticket_constants_def (w z one two eight children : Nat) :
    sharpEMUniform (fun V s => sharpEMTicketConstants V (s w) (s z) (s one) (s two) (s eight) (s children)) :=
  (uni_em_ticket_omega_def w).both ((uni_em_ticket_zero_def z).both
    ((uni_em_ticket_tag_def 1 one).both ((uni_em_ticket_tag_def 2 two).both
      ((uni_em_ticket_tag_def 8 eight).both (uni_em_ticket_children_def children)))))

theorem uni_em_ticket_masks_def (i : Nat) :
    sharpEMUniform (fun V s => s i = sharpLiteralMasks V) := by
  have tag := uni_em_ticket_tag_def
  have side := emTicketPairDef (emTicketPairDef (tag 5) (tag 6)) (emTicketPairDef (tag 7) (tag 7))
  exact emTicketUnionDef (emTicketUnionDef (emTicketPairDef
    (emTicketPairDef (emTicketPairDef (uni_em_ticket_zero_def) (emTicketPairDef (tag 0) (tag 1)))
      (emTicketPairDef (emTicketPairDef (tag 2) (tag 3)) (emTicketPairDef (tag 4) (tag 4))))
    (emTicketPairDef side side))) i

theorem uni_atomic_definable (el er ml mr mk p c g : Nat) :
    sharpEMUniform (fun V s => sharpAtomic V (s el) (s er) (s ml) (s mr) (s mk) (s p) (s c) (s g)) := by
  unfold sharpAtomic
  emUniformD

theorem uni_truth_step_definable (a l r q h t i : Nat) :
    sharpEMUniform (fun V s => sharpTruthStep V (s a) (s l) (s r) (s q) (s h) (s t) (s i)) := by
  unfold sharpTruthStep
  emUniformD

theorem uni_em_ticket_syntax_at_def
    (w child masks z t1 t2 t3 t4 t5 t6 t7 P C el er ml mr mk fl fr bd : Nat) :
    sharpEMUniform (fun V s => sharpEMTicketSyntaxAt V (s w) (s child) (s masks) (s z)
      (s t1) (s t2) (s t3) (s t4) (s t5) (s t6) (s t7) (s P) (s C)
      (s el) (s er) (s ml) (s mr) (s mk) (s fl) (s fr) (s bd)) := by
  unfold sharpEMTicketSyntaxAt Sets.Product Rel sharpRootRead sharpChildRead sharpParserRanks sharpTagAt
  repeat first | apply sharpEMUniform.graph | apply sharpEMUniform.sub | apply sharpEMUniform.orderedEq | apply sharpEMUniform.atom
               | apply sharpEMUniform.atPair | apply sharpEMUniform.equal | apply sharpEMUniform.both | apply sharpEMUniform.iff
               | apply sharpEMUniform.imp | apply sharpEMUniform.some | apply sharpEMUniform.every

theorem uni_em_ticket_truth_at_def
    (w z A U C E T el er ml mr mk fl fr bd : Nat) :
    sharpEMUniform (fun V s => sharpEMTicketTruthAt V (s w) (s z) (s A) (s U) (s C) (s E)
      (s T) (s el) (s er) (s ml) (s mr) (s mk) (s fl) (s fr) (s bd)) := by
  unfold sharpEMTicketTruthAt Sets.Product Rel sharpAssignmentPushAt
  repeat first | apply uni_atomic_definable | apply uni_truth_step_definable
               | apply sharpEMUniform.graph | apply sharpEMUniform.orderedEq | apply sharpEMUniform.atom | apply sharpEMUniform.atPair
               | apply sharpEMUniform.equal | apply sharpEMUniform.succEq | apply sharpEMUniform.both | apply sharpEMUniform.iff
               | apply sharpEMUniform.either | apply sharpEMUniform.imp | apply sharpEMUniform.some | apply sharpEMUniform.every

/-- All literal syntax parameters are determined in the original
membership language, including the grammar masks and parser tags. -/
theorem uni_em_ticket_literal_syntax_def
    (P C el er ml mr mk fl fr bd : Nat) :
    sharpEMUniform (fun V s => sharpLiteralSyntax V (s P) (s C) (s el) (s er) (s ml)
      (s mr) (s mk) (s fl) (s fr) (s bd)) := by
  have d : sharpEMUniform (fun V s => ∃ w child masks z t1 t2 t3 t4 t5 t6 t7,
      w = V.omega ∧ child = sharpChildrenTags V ∧ masks = sharpLiteralMasks V ∧
      z = V.empty ∧ t1 = sharpTag V 1 ∧ t2 = sharpTag V 2 ∧ t3 = sharpTag V 3 ∧
      t4 = sharpTag V 4 ∧ t5 = sharpTag V 5 ∧ t6 = sharpTag V 6 ∧ t7 = sharpTag V 7 ∧
      sharpEMTicketSyntaxAt V w child masks z t1 t2 t3 t4 t5 t6 t7 (s P) (s C)
        (s el) (s er) (s ml) (s mr) (s mk) (s fl) (s fr) (s bd)) := by
    repeat first | apply uni_em_ticket_omega_def
                 | apply uni_em_ticket_children_def | apply uni_em_ticket_masks_def
                 | apply uni_em_ticket_zero_def | apply uni_em_ticket_tag_def
                 | apply uni_em_ticket_syntax_at_def | apply sharpEMUniform.some | apply sharpEMUniform.both
  apply d.congr
  intro V s
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
    exact (sharp_em_ticket_syntax_at_exact V _ _ _ _ _ _ _ _ _ _).mp h
  · intro h
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      (sharp_em_ticket_syntax_at_exact V _ _ _ _ _ _ _ _ _ _).mpr h⟩

/-- This definition retains the unmodified frame projections. The
reverse direction only needs assignment push and the node rank map. -/
theorem uni_em_ticket_frame_def (A U C E T : Nat) :
    sharpEMUniform (fun V s => sharpEMTicketFrame V (s A) (s U) (s C) (s E) (s T)) := by
  have d : sharpEMUniform (fun V s => ∃ w z P el er ml mr mk fl fr bd,
      w = V.omega ∧ z = V.empty ∧ sharpLiteralSyntax V P (s C) el er ml mr mk fl fr bd ∧
      sharpEMTicketTruthAt V w z (s A) (s U) (s C) (s E) (s T) el er ml mr mk fl fr bd) := by
    repeat first | apply uni_em_ticket_omega_def
                 | apply uni_em_ticket_zero_def | apply uni_em_ticket_literal_syntax_def
                 | apply uni_em_ticket_truth_at_def | apply sharpEMUniform.some | apply sharpEMUniform.both
  apply d.congr
  intro V s
  constructor
  · rintro ⟨_,_,P,el,er,ml,mr,mk,fl,fr,bd,rfl,rfl,syn,D,K,Y,L,R,Q,H,
      env,nodes,rk,ch,atom,quant,left,right,body,truth⟩
    let J : SharpTruthFrame V (s U) (s A) :=
      ⟨s C,s E,D,K,el,er,ml,mr,mk,fl,fr,bd,Y,L,R,Q,H,s T,nodes,fun a => (env a).mp,
        fun a x ha hx => by
          obtain ⟨b,bm,ab⟩ := sharp_assignment_push_exists hx ((env _).mp ha)
          exact ⟨b,(env _).mpr bm,ab⟩,
        rk,fun i j hi e => by
          obtain ⟨hj,h⟩ := ch i j hi e
          exact ⟨hj,h _ _ (rk.2 j hj).2 (rk.2 i hi).2⟩,
        atom,quant,left,right,body,truth⟩
    exact ⟨J,P,syn,env,rfl,rfl,rfl⟩
  · rintro ⟨J,P,syn,env,cc,ee,tt⟩
    rw [cc,ee,tt]
    refine ⟨_,_,P,J.EL,J.ER,J.ML,J.MR,J.Mk,J.Fl,J.Fr,J.Bdy,rfl,rfl,syn,
      J.D,J.Rank,J.A,J.L,J.R,J.Q,J.H,env,J.nodes,J.ranking,?_,
      J.atomic,J.quant,J.left,J.right,J.body,J.truth⟩
    intro i j hi e
    obtain ⟨hj,h⟩ := J.children _ _ hi e
    exact ⟨hj,fun _ _ aj bi => (map_at J.ranking aj).symm ▸ (map_at J.ranking bi).symm ▸ h⟩


end IU13B2.Dyadic.InternalTree.Loom.sharpEMUniform
