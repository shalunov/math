import SharpActualEMTicketCoherence
import SharpActualEMTicketR3Prelude

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A U W W' R R' B B' Eval Eval' P P' K K' Q Q' S S' : V.obj}

/-- The output reads of sharp_actual_def_ticket_order, retaining the
genuine bound graph and literal normalized-ticket comparison. -/
structure SharpEMR3Order (V : ZFCModel.{0}) (B R Bound Local P : V.obj) : Prop where
  map : V.Map Bound B V.omega
  order : SharpActualSetWellorder V B P
  bound : ∀ q b, V.atPair Bound q b ↔ V.mem q B ∧ V.mem b V.omega ∧ sharpDefTicketBound V q b
  same : ∀ x y, V.atPair Local x y ↔ V.mem x B ∧ V.mem y B ∧ sharpTicketSameBoundLess V
    (sharpTag V 8) (sharpActualBit V) (V.succ V.empty) Bound R x y
  edge : ∀ x y, V.atPair P x y ↔ V.mem x B ∧ V.mem y B ∧
    (V.mem (V.app Bound x) (V.app Bound y) ∨
      V.app Bound x = V.app Bound y ∧ V.atPair Local x y)

private theorem ticketEnv {T : SharpTruthFrame V U A} {x X b u tags bit one : V.obj}
    (real : sharpDefTicketValue T x X)
    (norm : sharpNormalizedDefTicketAt V tags bit one b x u) :
    ∃ i f p r, u = V.ordered i (V.ordered f (V.ordered p r)) ∧ V.Map r b U := by
  obtain ⟨_,_,_,_,_,e,k,a,_,rep,_⟩ := real
  obtain ⟨b₀,C₀,i₀,R₀,r₀,h,_,_,_,_,mr,_⟩ := rep
  obtain ⟨C,i,M,r,scope,arr,_,_,p,w,shape,ep,ew,eu,_⟩ := norm
  obtain ⟨_,_,_,rfl,rfl,rfl,eq⟩ := shape
  have same : sharpDefTicketObj V b₀ C₀ i₀ R₀ r₀ = sharpDefTicketObj V b C i M r :=
    h.symm.trans eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := sharp_def_ticket_fields same
  exact ⟨_,_,_,_,by rw [eu,ew,ep],mr⟩

/-- Only the last lexicographic key can consult R. Its two environments
are maps into U as a consequence of the actual ticket representations. -/
theorem sharp_actual_em_ticket_code_congr
    {T : SharpTruthFrame V U A} {x y X Y b u v tags bit one : V.obj}
    (hx : sharpDefTicketValue T x X) (hy : sharpDefTicketValue T y Y)
    (nx : sharpNormalizedDefTicketAt V tags bit one b x u)
    (ny : sharpNormalizedDefTicketAt V tags bit one b y v)
    (prior : ∀ a d, V.mem a U → V.mem d U → (V.atPair R a d ↔ V.atPair R' a d)) :
    sharpTicketCodeLess V tags b R u v ↔ sharpTicketCodeLess V tags b R' u v := by
  obtain ⟨i,f,p,r,rfl,mr⟩ := ticketEnv hx nx
  obtain ⟨j,g,q,s,rfl,ms⟩ := ticketEnv hy ny
  rw [sharp_ticket_code_less_read,sharp_ticket_code_less_read]
  have lex : sharpInternalLex V R b r s ↔ sharpInternalLex V R' b r s :=
    sharp_internal_lex_by_congr (R := V.atPair R) (S := V.atPair R') mr ms prior
  rw [lex]

variable {Bound Local Bound' Local' : V.obj}

/-- Compare independent R3 choices. No equality of the submitted
comparison graphs, rank tables, or normalization witnesses is assumed. -/
theorem sharp_actual_em_r3_order_edges
    {T : SharpTruthFrame V U A}
    (real : ∀ i, V.mem i B → ∃ X, sharpDefTicketValue T i X)
    (left : SharpEMR3Order V B R Bound Local P)
    (right : SharpEMR3Order V B R' Bound' Local' P')
    (prior : ∀ x y, V.mem x U → V.mem y U → (V.atPair R x y ↔ V.atPair R' x y)) :
    Bound = Bound' ∧ (∀ i j, V.atPair Local i j ↔ V.atPair Local' i j) ∧
      ∀ i j, V.atPair P i j ↔ V.atPair P' i j := by
  have eq : Bound = Bound' := by
    apply V.laws.ext
    intro p
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := left.map.1 _ h
      exact (right.bound _ _).mpr ((left.bound _ _).mp h)
    · intro h
      obtain ⟨i,_,rfl⟩ := right.map.1 _ h
      exact (left.bound _ _).mpr ((right.bound _ _).mp h)
  subst Bound'
  have loc (i j : V.obj) : V.atPair Local i j ↔ V.atPair Local' i j := by
    rw [left.same,right.same]
    refine and_congr_right fun ib => and_congr_right fun jb => ?_
    obtain ⟨_,hx⟩ := real _ ib
    obtain ⟨_,hy⟩ := real _ jb
    unfold sharpTicketSameBoundLess
    refine exists_congr fun b => exists_congr fun u => exists_congr fun v =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr_right fun nx => and_congr_right fun ny => ?_))
    exact sharp_actual_em_ticket_code_congr hx hy nx ny prior
  refine ⟨rfl,loc,fun i j => ?_⟩
  rw [left.edge,right.edge,loc]

/-- Two independently selected literal value banks determine the same
successor. The ticket-order comparison is derived from the R3 reads. -/
theorem sharp_actual_em_r3_ticket_coherence
    {T J : SharpTruthFrame V U A}
    (left : SharpEMTicketStep V U W R B Eval P K Q S)
    (right : SharpEMTicketStep V U W' R' B' Eval' P' K' Q' S')
    (em : V.Map Eval B W) (eo : V.Onto Eval B W)
    (em' : V.Map Eval' B' W') (eo' : V.Onto Eval' B' W')
    (read : ∀ i x, V.atPair Eval i x ↔ sharpDefTicketValue T i x)
    (read' : ∀ i x, V.atPair Eval' i x ↔ sharpDefTicketValue J i x)
    (agree : ∀ i x, sharpDefTicketValue T i x ↔ sharpDefTicketValue J i x)
    (ord : SharpEMR3Order V B R Bound Local P) (ord' : SharpEMR3Order V B' R' Bound' Local' P')
    (prior : ∀ x y, V.mem x U → V.mem y U → (V.atPair R x y ↔ V.atPair R' x y)) :
    B = B' ∧ W = W' ∧ Eval = Eval' ∧ Bound = Bound' ∧
      (∀ i j, V.atPair P i j ↔ V.atPair P' i j) ∧ K = K' ∧ Q = Q' ∧ S = S' := by
  have same (i x : V.obj) := (read i x).trans ((agree i x).trans (read' i x).symm)
  obtain ⟨rfl,rfl,rfl⟩ := sharp_actual_em_ticket_bank_ext em eo em' eo' same
  have real (i : V.obj) (ib : V.mem i B) : ∃ X, sharpDefTicketValue T i X :=
    ⟨_,(read _ _).mp (em.2 _ ib).2⟩
  obtain ⟨bound,_,compare⟩ := sharp_actual_em_r3_order_edges real ord ord' prior
  exact ⟨rfl,rfl,rfl,bound,compare,sharp_actual_em_ticket_coherence left right (fun _ => Iff.rfl)
    (fun _ _ _ _ => Iff.rfl) (fun i j _ _ => compare i j) prior⟩

end IU13B2.Dyadic.InternalTree.Loom
