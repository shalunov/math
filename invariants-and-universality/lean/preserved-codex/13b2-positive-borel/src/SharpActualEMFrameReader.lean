import SharpActualEMRegisterTables
import SharpActualEMTicketFrameDef
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- Strengthening of SharpActualEMLiteralRows. Keep the Tarski
certificate for the actual decoder table as well as its row clauses. -/
theorem sharp_actual_em_literal_frame_rows (G : SharpEMDecoder V) (U Par : V.obj) :
    ∃ E D Entry S Rows W, sharpEMTicketFrame V Par U G.C E S ∧
      SharpEMReads G U Par E D Entry S Rows W := by
  obtain ⟨E,D,Rank,A,L,R,Q,H,Entry,S,T,W,env,nodes,rk,kids,atoms,quant,left,right,
    body,input,truth,unique,term,collect⟩ :=
    sharp_parsed_def_step U G.C G.K G.EL G.ER G.ML G.MR G.Mk Par G.Fl G.Fr G.Bdy
      G.rank G.decrease
  have lit : sharpLiteralMarkedDef V Par U W :=
    ⟨_,_,_,_,_,_,_,_,_,_,G.literal,E,D,Rank,A,L,R,Q,H,Entry,S,T,
      env,nodes,rk,kids,atoms,quant,left,right,body,input,truth,unique,term,collect⟩
  have node (c g : V.obj) (cc : V.mem c G.C) (gm : V.Map g V.omega U) :
      V.mem (V.ordered c g) D := (nodes _).mpr ⟨c,g,cc,(env _).mpr gm,rfl⟩
  have fields {c g : V.obj} (n : V.mem (V.ordered c g) D) :
      V.mem c G.C ∧ V.Map g V.omega U := by
    obtain ⟨c',g',cc,ge,eq⟩ := (nodes _).mp n
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact ⟨cc,(env _).mp ge⟩
  let J : SharpTruthFrame V U Par :=
    ⟨G.C,E,D,Rank,G.EL,G.ER,G.ML,G.MR,G.Mk,G.Fl,G.Fr,G.Bdy,A,L,R,Q,H,S,nodes,fun a => (env a).mp,
      fun a x ha hx => by
        obtain ⟨b,bm,ab⟩ := sharp_assignment_push_exists hx ((env _).mp ha)
        exact ⟨b,(env _).mpr bm,ab⟩,
      rk,kids,atoms,quant,left,right,body,truth⟩
  refine ⟨E,D,Entry,S,T,W,⟨J,G.P,G.literal,env,rfl,rfl,rfl⟩,lit,env,nodes,?_,term,?_,?_⟩
  · intro c g cc gm
    have nd := node c g cc gm
    have atom : V.mem (V.ordered c g) A ↔ sharpAtomic V G.EL G.ER G.ML G.MR G.Mk Par c g := by
      constructor
      · intro h
        obtain ⟨_,d,b,e,q⟩ := (atoms _).mp h
        obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
        exact q
      · exact fun h => (atoms _).mpr ⟨nd,c,g,rfl,h⟩
    have imp : (∃ p q, V.atPair L (V.ordered c g) p ∧ V.atPair R (V.ordered c g) q ∧
        (V.mem p S → V.mem q S)) ↔
        ∃ d e, V.mem d G.C ∧ V.mem e G.C ∧ V.atPair G.Fl c d ∧ V.atPair G.Fr c e ∧
          (V.atPair S d g → V.atPair S e g) := by
      constructor
      · rintro ⟨p,q,lp,rq,f⟩
        have pd := (sharp_rel_bound left _ _ lp).2
        have qd := (sharp_rel_bound right _ _ rq).2
        obtain ⟨u,d,b,eq,rfl,fl⟩ := (left.2 _ _ nd pd).mp lp
        obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
        obtain ⟨v,e,b',eq',rfl,fr⟩ := (right.2 _ _ nd qd).mp rq
        obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq'
        exact ⟨d,e,(fields pd).1,(fields qd).1,fl,fr,f⟩
      · rintro ⟨d,e,dc,ec,fl,fr,f⟩
        exact ⟨_,_,(left.2 _ _ nd (node _ _ dc gm)).mpr ⟨c,d,g,rfl,rfl,fl⟩,
          (right.2 _ _ nd (node _ _ ec gm)).mpr ⟨c,e,g,rfl,rfl,fr⟩,f⟩
    have tag : V.mem (V.ordered c g) Q ↔ ∃ d, V.mem d G.C ∧ V.atPair G.Bdy c d := by
      constructor
      · intro h
        obtain ⟨_,u,b,d,eq,cd⟩ := (quant _).mp h
        obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
        exact ⟨d,(sharp_rel_bound G.literal.2.2.2.2.2.2.2.2.2 _ _ cd).2,cd⟩
      · exact fun ⟨d,_,cd⟩ => (quant _).mpr ⟨nd,c,g,d,rfl,cd⟩
    have all : (∀ p, V.atPair H (V.ordered c g) p → V.mem p S) ↔
        ∀ d x, V.mem d G.C → V.atPair G.Bdy c d → V.mem x U → sharpEMInst V U S d g x := by
      constructor
      · intro f d x dc cd xu
        obtain ⟨b,bm,sh⟩ := sharp_assignment_push_exists xu gm
        exact ⟨b,bm,sh,f _ ((body _ _ nd (node _ _ dc bm)).mpr ⟨c,d,g,b,x,rfl,rfl,cd,xu,sh⟩)⟩
      · intro f p edge
        have pd := (kids _ _ nd (.inr (.inr edge))).1
        obtain ⟨u,d,a,b,x,eq,rfl,cd,xu,sh⟩ := (body _ _ nd pd).mp edge
        obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
        obtain ⟨b',bm',sh',yes⟩ := f d x (fields pd).1 cd xu
        exact sharp_assignment_push_unique gm bm' (fields pd).2 sh' sh ▸ yes
    exact (truth _).trans ((show _ ↔ sharpTruthStep V A L R Q H S (V.ordered c g)
      from ⟨And.right,fun h => ⟨nd,h⟩⟩).trans (or_congr atom (or_congr imp (and_congr tag all))))
  · intro c g x cc gm xu
    have nd := node c g cc gm
    rw [term _ _ nd xu]
    constructor
    · rintro ⟨p,px,ps⟩
      have pd := ((truth _).mp ps).1
      obtain ⟨d,b,t,eq,rfl,sh⟩ := (input _ _ _ nd xu pd).mp px
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨t,(fields pd).2,sh,ps⟩
    · rintro ⟨b,bm,sh,ps⟩
      exact ⟨_,(input _ _ _ nd xu (node _ _ cc bm)).mpr ⟨c,g,b,rfl,rfl,sh⟩,ps⟩
  · intro X
    rw [collect]
    apply exists_congr
    intro i
    apply and_congr_right
    intro id'
    apply forall_congr'
    intro x
    exact iff_congr Iff.rfl (and_congr_right fun xu => (term i x id' xu).symm)

variable {V : ZFCModel.{0}} {G : SharpEMDecoder V}
  {U A E D I S R W E' D' I' S' R' W' O O' P Plus P' Plus' : V.obj}

theorem sharp_actual_em_common_truth
    (old : SharpEMReads G U A E D I S R W)
    (new : SharpEMReads G U A E' D' I' S' R' W') :
    ∀ c a, V.mem c G.C → V.Map a V.omega U → (V.atPair S c a ↔ V.atPair S' c a) := by
  obtain ⟨F,r⟩ := V.relate U U (V.env U) (fun s => s 0 = s 1) (by int16410)
  change V.Rel U U F (fun x y => x = y) at r
  obtain ⟨fm,f⟩ := r.map (fun x xu => ⟨x,xu,rfl,fun _ _ e => e.symm⟩)
  have fi : V.InjOn F U := fun x y xu yu eq => (f _ xu).trans (eq.trans (f _ yu).symm)
  have fo : V.Onto F U U := fun x xu => ⟨x,xu,(f _ xu).symm⟩
  have mem (x y : V.obj) (xu : V.mem x U) (yu : V.mem y U) :
      V.mem (V.app F x) (V.app F y) ↔ V.mem x y := by rw [← f _ xu,← f _ yu]
  have mark (x : V.obj) (xu : V.mem x U) : V.mem (V.app F x) A ↔ V.mem x A := by rw [← f _ xu]
  have h := sharp_actual_em_all_code_collapse old new (fun _ h => h) fm fi fo mem mark
    (fun _ _ _ _ h => h)
  intro c b cc bm
  refine h c b b cc bm bm ?_
  intro n y z ny nz
  exact (r.2 _ _ (pair_domain bm ny).2 (pair_domain bm nz).2).mpr
    ((map_at bm ny).symm.trans (map_at bm nz))

theorem sharp_actual_em_frame_reader {C : V.obj}
    (frame : sharpEMTicketFrame V A U C E S)
    (read : SharpEMReads G U A E' D' I' S' R' W') :
    C = G.C ∧ ∀ c a, V.mem c C → V.Map a V.omega U → (V.atPair S c a ↔ V.atPair S' c a) := by
  obtain ⟨_,_,_,_,_,_,f,r⟩ := sharp_actual_em_literal_frame_rows G U A
  obtain ⟨J,p,syn,env,rfl,rfl,rfl⟩ := frame
  obtain ⟨K,q,syn',env',cc,_,ss⟩ := f
  obtain ⟨eq,_,eq'⟩ := sharp_actual_em_ticket_frames syn syn' env env'
  rw [eq,eq',← cc,← ss]
  exact ⟨rfl,sharp_actual_em_common_truth r read⟩
end IU13B2.Dyadic.InternalTree.Loom
