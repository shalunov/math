import SharpActualEMTicketR3Coherence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

private theorem em_ticket_rel_unique {V : ZFCModel.{0}} {D E L R : V.obj}
    {read : V.obj → V.obj → Prop} (l : V.Rel D E L read) (r : V.Rel D E R read) :
    L = R := by
  apply V.laws.ext
  intro p
  constructor
  · intro hp
    obtain ⟨x,y,hx,hy,rfl⟩ := l.1 p hp
    exact (r.2 x y hx hy).mpr ((l.2 x y hx hy).mp hp)
  · intro hp
    obtain ⟨x,y,hx,hy,rfl⟩ := r.1 p hp
    exact (l.2 x y hx hy).mpr ((r.2 x y hx hy).mp hp)

variable {V : ZFCModel.{0}} {U A P P' : V.obj}

/-- The mark and full literal syntax determine the truth table even if
the two choices of ranks and of body graphs differ. -/
theorem sharp_actual_em_ticket_frames {T J : SharpTruthFrame V U A}
    (left : sharpLiteralSyntax V P T.C T.EL T.ER T.ML T.MR T.Mk T.Fl T.Fr T.Bdy)
    (right : sharpLiteralSyntax V P' J.C J.EL J.ER J.ML J.MR J.Mk J.Fl J.Fr J.Bdy)
    (full : ∀ a, V.mem a T.E ↔ V.Map a V.omega U)
    (full' : ∀ a, V.mem a J.E ↔ V.Map a V.omega U) :
    T.C = J.C ∧ T.E = J.E ∧ T.S = J.S := by
  have pc : P = P' := V.laws.ext _ _ fun x => (left.1 x).trans (right.1 x).symm
  subst P'
  have cc : T.C = J.C := V.laws.ext _ _ fun x => (left.2.1 x).trans (right.2.1 x).symm
  have ee : T.E = J.E := V.laws.ext _ _ fun x => (full x).trans (full' x).symm
  have dd : T.D = J.D := V.laws.ext _ _ fun x => by
    rw [T.nodes,J.nodes]
    simp only [cc,ee]
  obtain ⟨_,_,el,er,ml,mr,mk,fl,fr,bd⟩ := left
  rw [cc] at el er ml mr mk fl fr bd
  obtain ⟨_,_,jel,jer,jml,jmr,jmk,jfl,jfr,jbd⟩ := right
  have el' := em_ticket_rel_unique el jel
  have er' := em_ticket_rel_unique er jer
  have ml' := em_ticket_rel_unique ml jml
  have mr' := em_ticket_rel_unique mr jmr
  have mk' := em_ticket_rel_unique mk jmk
  have fl' := em_ticket_rel_unique fl jfl
  have fr' := em_ticket_rel_unique fr jfr
  have bd' := em_ticket_rel_unique bd jbd
  have aeq : T.A = J.A := V.laws.ext _ _ fun p => by
    rw [T.atomic,J.atomic]
    simp only [dd,el',er',ml',mr',mk']
  have qeq : T.Q = J.Q := V.laws.ext _ _ fun p => by
    rw [T.quant,J.quant]
    simp only [dd,bd']
  have ll := T.left
  have rr := T.right
  simp only [dd,fl'] at ll
  simp only [dd,fr'] at rr
  have leq := em_ticket_rel_unique ll J.left
  have req := em_ticket_rel_unique rr J.right
  refine ⟨cc,ee,sharp_tarski_unique T.ranking T.children T.truth ?_⟩
  intro i
  rw [J.truth,← dd]
  refine and_congr_right fun id => ?_
  have jd : V.mem i J.D := dd ▸ id
  have hi (j : V.obj) : V.atPair T.H i j ↔ V.atPair J.H i j := by
    by_cases dj : V.mem j T.D
    · rw [T.body _ _ id dj,J.body _ _ jd (dd ▸ dj)]
      simp only [bd']
    · exact ⟨fun e => (dj (T.children _ _ id (.inr (.inr e))).1).elim,
        fun e => (dj (dd.symm ▸ (J.children _ _ jd (.inr (.inr e))).1)).elim⟩
  simp only [sharpTruthStep,aeq,leq,req,qeq,hi]

theorem sharp_actual_em_ticket_frame_values {T J : SharpTruthFrame V U A}
    (left : sharpLiteralSyntax V P T.C T.EL T.ER T.ML T.MR T.Mk T.Fl T.Fr T.Bdy)
    (right : sharpLiteralSyntax V P' J.C J.EL J.ER J.ML J.MR J.Mk J.Fl J.Fr J.Bdy)
    (full : ∀ a, V.mem a T.E ↔ V.Map a V.omega U)
    (full' : ∀ a, V.mem a J.E ↔ V.Map a V.omega U) :
    ∀ i x, sharpDefTicketValue T i x ↔ sharpDefTicketValue J i x := by
  obtain ⟨cc,ee,ss⟩ := sharp_actual_em_ticket_frames left right full full'
  intro i x
  unfold sharpDefTicketValue sharpDefTicketRep sharpFrameDefines
  simp only [cc,ee,ss]

/-- Keep syntax and assignment completeness alongside the bank so that an
independently generated frame can be compared without any agreement axiom. -/
structure SharpEMLiteralTicketBank (V : ZFCModel.{0}) (U A W R B Eval O : V.obj) : Prop where
  map : V.Map Eval B W
  onto : V.Onto Eval B W
  literal : ∃ T : SharpTruthFrame V U A, ∃ p,
    sharpLiteralSyntax V p T.C T.EL T.ER T.ML T.MR T.Mk T.Fl T.Fr T.Bdy ∧
    (∀ a, V.mem a T.E ↔ V.Map a V.omega U) ∧
    ∀ i x, V.atPair Eval i x ↔ sharpDefTicketValue T i x
  compare : ∃ b l, SharpEMR3Order V B R b l O

/-- The unique actual successor across all full literal banks over the
same marked carrier. Only the old edges need agree on that carrier. -/
theorem sharp_actual_em_literal_ticket_unique {W R B Eval O : V.obj} (sub : V.sub U W)
    (old : SharpActualSetWellorder V U R)
    (bank : SharpEMLiteralTicketBank V U A W R B Eval O) :
    ∃ K Q S J, SharpEMTicketStep V U W R B Eval O K Q S ∧
      V.Rel W B J (fun x i => V.atPair Eval i x) ∧ SharpEMChoice V W B O J W K ∧
      sharpEMMinima V W S ∧
      ∀ W' R' B' Eval' O' K' Q' S',
        SharpEMLiteralTicketBank V U A W' R' B' Eval' O' →
        (∀ x y, V.mem x U → V.mem y U → (V.atPair R x y ↔ V.atPair R' x y)) →
        SharpEMTicketStep V U W' R' B' Eval' O' K' Q' S' →
        B = B' ∧ W = W' ∧ Eval = Eval' ∧
        (∀ i j, V.atPair O i j ↔ V.atPair O' i j) ∧ K = K' ∧ Q = Q' ∧ S = S' := by
  obtain ⟨_,_,ord⟩ := bank.compare
  obtain ⟨K,Q,S,J,step,rel,choice,minima,_⟩ :=
    sharp_actual_em_ticket_unique sub old ord.order bank.map bank.onto
  refine ⟨K,Q,S,J,step,rel,choice,minima,?_⟩
  intro W' R' B' Eval' O' K' Q' S' other prior step'
  obtain ⟨_,_,ord'⟩ := other.compare
  obtain ⟨T,_,syn,full,read⟩ := bank.literal
  obtain ⟨T',_,syn',full',read'⟩ := other.literal
  have agree := sharp_actual_em_ticket_frame_values syn syn' full full'
  obtain ⟨be,we,evale,_,rest⟩ := sharp_actual_em_r3_ticket_coherence step step'
    bank.map bank.onto other.map other.onto read read' agree ord ord' prior
  exact ⟨be,we,evale,rest⟩

end IU13B2.Dyadic.InternalTree.Loom
