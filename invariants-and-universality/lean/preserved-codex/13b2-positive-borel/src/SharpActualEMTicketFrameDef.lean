import SharpActualEMTicketFrameAt
import SharpActualEMTicketConstants
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

private theorem emTicketPairDef {V : ZFCModel.{0}} {x y : V.obj}
    (hx : ∀ i, V.D (fun s => s i = x)) (hy : ∀ i, V.D (fun s => s i = y)) :
    ∀ i, V.D (fun s => s i = V.pair x y) := by
  intro i
  have d : V.D (fun s => ∀ t, V.mem t (s i) ↔ t = x ∨ t = y) := by
    apply D.every
    exact (D.atom V 0 (i+1)).iff ((hx 0).either (hy 0))
  exact d.congr fun _ => ⟨fun h => V.laws.ext _ _ fun z => (h _).trans
    (V.laws.pair_spec _ _ z).symm,fun h => by rw [h]; exact V.laws.pair_spec _ _⟩

private theorem emTicketUnionDef {V : ZFCModel.{0}} {x : V.obj}
    (hx : ∀ i, V.D (fun s => s i = x)) :
    ∀ i, V.D (fun s => s i = V.sUnion x) := by
  intro i
  have d : V.D (fun s => ∃ u, u = x ∧ ∀ z, V.mem z (s i) ↔ ∃ y, V.mem y u ∧ V.mem z y) := by
    apply D.some
    apply D.both (hx 0)
    int16410
  apply d.congr
  intro s
  exact ⟨fun ⟨_,rfl,h⟩ => V.laws.ext _ _ fun z => (h z).trans
    (V.laws.union_spec _ _).symm,fun h => ⟨_,rfl,by rw [h]; exact V.laws.union_spec _⟩⟩

theorem sharp_em_ticket_masks_def (V : ZFCModel.{0}) (i : Nat) :
    V.D (fun s => s i = sharpLiteralMasks V) := by
  have tag := sharp_em_ticket_tag_def V
  have side := emTicketPairDef (emTicketPairDef (tag 5) (tag 6)) (emTicketPairDef (tag 7) (tag 7))
  exact emTicketUnionDef (emTicketUnionDef (emTicketPairDef
    (emTicketPairDef (emTicketPairDef (sharp_em_ticket_zero_def V) (emTicketPairDef (tag 0) (tag 1)))
      (emTicketPairDef (emTicketPairDef (tag 2) (tag 3)) (emTicketPairDef (tag 4) (tag 4))))
    (emTicketPairDef side side))) i

/-- All literal syntax parameters are determined in the original
membership language, including the grammar masks and parser tags. -/
theorem sharp_em_ticket_literal_syntax_def (V : ZFCModel.{0})
    (P C el er ml mr mk fl fr bd : Nat) :
    V.D (fun s => sharpLiteralSyntax V (s P) (s C) (s el) (s er) (s ml)
      (s mr) (s mk) (s fl) (s fr) (s bd)) := by
  have d : V.D (fun s => ∃ w child masks z t1 t2 t3 t4 t5 t6 t7,
      w = V.omega ∧ child = sharpChildrenTags V ∧ masks = sharpLiteralMasks V ∧
      z = V.empty ∧ t1 = sharpTag V 1 ∧ t2 = sharpTag V 2 ∧ t3 = sharpTag V 3 ∧
      t4 = sharpTag V 4 ∧ t5 = sharpTag V 5 ∧ t6 = sharpTag V 6 ∧ t7 = sharpTag V 7 ∧
      sharpEMTicketSyntaxAt V w child masks z t1 t2 t3 t4 t5 t6 t7 (s P) (s C)
        (s el) (s er) (s ml) (s mr) (s mk) (s fl) (s fr) (s bd)) := by
    repeat first | apply sharp_em_ticket_omega_def
                 | apply sharp_em_ticket_children_def | apply sharp_em_ticket_masks_def
                 | apply sharp_em_ticket_zero_def | apply sharp_em_ticket_tag_def
                 | apply sharp_em_ticket_syntax_at_def | apply D.some | apply D.both
  apply d.congr
  intro s
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
    exact (sharp_em_ticket_syntax_at_exact V _ _ _ _ _ _ _ _ _ _).mp h
  · intro h
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      (sharp_em_ticket_syntax_at_exact V _ _ _ _ _ _ _ _ _ _).mpr h⟩

def sharpEMTicketFrame (V : ZFCModel.{0}) (A U C E T : V.obj) : Prop :=
  ∃ J : SharpTruthFrame V U A, ∃ p,
    sharpLiteralSyntax V p J.C J.EL J.ER J.ML J.MR J.Mk J.Fl J.Fr J.Bdy ∧
    (∀ a, V.mem a J.E ↔ V.Map a V.omega U) ∧ C = J.C ∧ E = J.E ∧ T = J.S

/-- This definition retains the unmodified frame projections. The
reverse direction only needs assignment push and the node rank map. -/
theorem sharp_em_ticket_frame_def (V : ZFCModel.{0}) (A U C E T : Nat) :
    V.D (fun s => sharpEMTicketFrame V (s A) (s U) (s C) (s E) (s T)) := by
  have d : V.D (fun s => ∃ w z P el er ml mr mk fl fr bd,
      w = V.omega ∧ z = V.empty ∧ sharpLiteralSyntax V P (s C) el er ml mr mk fl fr bd ∧
      sharpEMTicketTruthAt V w z (s A) (s U) (s C) (s E) (s T) el er ml mr mk fl fr bd) := by
    repeat first | apply sharp_em_ticket_omega_def
                 | apply sharp_em_ticket_zero_def | apply sharp_em_ticket_literal_syntax_def
                 | apply sharp_em_ticket_truth_at_def | apply D.some | apply D.both
  apply d.congr
  intro s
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

end IU13B2.Dyadic.InternalTree.Loom
