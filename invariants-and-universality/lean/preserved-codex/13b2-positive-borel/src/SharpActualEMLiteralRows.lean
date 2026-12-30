import SharpLiteralDefUnique

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- One shared decoder for the two literal marked levels. -/
structure SharpEMDecoder (V : ZFCModel.{0}) where
  P : V.obj
  C : V.obj
  K : V.obj
  EL : V.obj
  ER : V.obj
  ML : V.obj
  MR : V.obj
  Mk : V.obj
  Fl : V.obj
  Fr : V.obj
  Bdy : V.obj
  literal : sharpLiteralSyntax V P C EL ER ML MR Mk Fl Fr Bdy
  rank : V.Map K C V.omega
  decrease : ∀ c d, V.mem c C → V.mem d C →
    (V.atPair Fl c d ∨ V.atPair Fr c d ∨ V.atPair Bdy c d) →
    V.mem (V.app K d) (V.app K c)

theorem sharp_actual_em_decoder (V : ZFCModel.{0}) : Nonempty (SharpEMDecoder V) := by
  obtain ⟨P,C,K,prod,rank,code,atoms,ops⟩ := sharp_grammar_decoder V V.omega
    (sharpChildrenTags V) (sharpLiteralMasks V)
  obtain ⟨EL,el⟩ := atoms (sharpTag V 0)
  obtain ⟨ER,er⟩ := atoms (sharpTag V 1)
  obtain ⟨ML,ml⟩ := atoms (sharpTag V 2)
  obtain ⟨MR,mr⟩ := atoms (sharpTag V 3)
  obtain ⟨Mk,mk⟩ := atoms (sharpTag V 4)
  obtain ⟨l,r,b⟩ := sharp_child_tags V
  obtain ⟨Fl,fl,dl⟩ := ops _ l
  obtain ⟨Fr,fr,dr⟩ := ops _ r
  obtain ⟨Bdy,body,db⟩ := ops _ b
  refine ⟨P,C,K,EL,ER,ML,MR,Mk,Fl,Fr,Bdy,
    ⟨prod,code,el,er,ml,mr,mk,fl,fr,body⟩,rank,?_⟩
  intro c d cc dc edge
  exact edge.elim (dl c d cc dc) (fun h => h.elim (dr c d cc dc) (db c d cc dc))

def sharpEMInst (V : ZFCModel.{0}) (U S c g x : V.obj) : Prop :=
  ∃ b, V.Map b V.omega U ∧ sharpAssignmentPush V g b x ∧ V.atPair S c b

def sharpEMClause (G : SharpEMDecoder V) (U A S c g : V.obj) : Prop :=
  sharpAtomic V G.EL G.ER G.ML G.MR G.Mk A c g ∨
  (∃ d e, V.mem d G.C ∧ V.mem e G.C ∧ V.atPair G.Fl c d ∧ V.atPair G.Fr c e ∧
    (V.atPair S d g → V.atPair S e g)) ∨
  ((∃ d, V.mem d G.C ∧ V.atPair G.Bdy c d) ∧
    ∀ d x, V.mem d G.C → V.atPair G.Bdy c d → V.mem x U → sharpEMInst V U S d g x)

/-- Rows is the actual terminal graph, Entry the original push graph. -/
structure SharpEMReads (G : SharpEMDecoder V) (U A E D Entry S Rows W : V.obj) : Prop where
  literal : sharpLiteralMarkedDef V A U W
  env : ∀ g, V.mem g E ↔ V.Map g V.omega U
  nodes : V.Product G.C E D
  step : ∀ c g, V.mem c G.C → V.Map g V.omega U →
    (V.atPair S c g ↔ sharpEMClause G U A S c g)
  terminal : ∀ i x, V.mem i D → V.mem x U →
    (V.atPair Rows i x ↔ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d S)
  inst : ∀ c g x, V.mem c G.C → V.Map g V.omega U → V.mem x U →
    (V.atPair Rows (V.ordered c g) x ↔ sharpEMInst V U S c g x)
  collect : ∀ X, V.mem X W ↔ ∃ i, V.mem i D ∧ ∀ x, V.mem x X ↔ V.mem x U ∧ V.atPair Rows i x

theorem sharp_actual_em_literal_rows (G : SharpEMDecoder V) (U Par : V.obj) :
    ∃ E D Entry S Rows W, SharpEMReads G U Par E D Entry S Rows W := by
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
  refine ⟨E,D,Entry,S,T,W,lit,env,nodes,?_,term,?_,?_⟩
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

end IU13B2.Dyadic.InternalTree.Loom
