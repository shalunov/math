import IU13BNativeRule5FrozenRootRank

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

open HistoryMark

/-- The evaluation part of the custody frozen_global_packet_rank_bank.
The assignment domain may be empty, and no name-value bound is needed.
Packet edges preserve the name graph. Both packet and assignment rank
are obtained by projection of the original parser certificate. -/
theorem frozen_global_of_rank
    {U Codes Names Pack K EL ER ML MR Mk Par Var Global Fl Fr Bdy : V.obj}
    (pack : V.Product Codes Names Pack) (rk : V.Map K Codes V.omega)
    (decrease : ∀ c c', V.mem c Codes → V.mem c' Codes →
      (V.atPair Fl c c' ∨ V.atPair Fr c c' ∨ V.atPair Bdy c c') →
      V.mem (V.app K c') (V.app K c)) :
    ∃ S, FrozenGlobal V U Pack EL ER ML MR Mk Par Var Global Fl Fr Bdy S := by
  obtain ⟨PK,prk,pread⟩ := frozen_packet_rank pack rk
  obtain ⟨LF,lf⟩ := sharp_bounded_lift Pack Fl
  obtain ⟨RF,rf⟩ := sharp_bounded_lift Pack Fr
  obtain ⟨BF,bf⟩ := sharp_bounded_lift Pack Bdy
  have half (X F : V.obj) (h : V.Rel Pack Pack X (frozenPacketEdge V F))
      (all : ∀ c c', V.mem c Codes → V.mem c' Codes → V.atPair F c c' →
        V.mem (V.app K c') (V.app K c))
      {p q : V.obj} (hp : V.mem p Pack) (hq : V.mem q Pack) (pq : V.atPair X p q) :
      V.mem (V.app PK q) (V.app PK p) := by
    obtain ⟨c,c',name,rfl,rfl,e⟩ := (h.2 _ _ hp hq).mp pq
    obtain ⟨x,y,cx,cy,eq⟩ := (pack _).mp hp
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    obtain ⟨x,y,c'x,c'y,eq'⟩ := (pack _).mp hq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq'
    rw [pread _ _ cx cy,pread _ _ c'x c'y]
    exact all _ _ cx c'x e
  have smaller : ∀ p q, V.mem p Pack → V.mem q Pack →
      (V.atPair LF p q ∨ V.atPair RF p q ∨ V.atPair BF p q) →
      V.mem (V.app PK q) (V.app PK p) := by
    intro p q hp hq e
    rcases e with ee|ee|ee
    · exact half LF Fl lf (fun c d hc hd ed => decrease c d hc hd (.inl ed)) hp hq ee
    · exact half RF Fr rf (fun c d hc hd ed => decrease c d hc hd (.inr (.inl ed))) hp hq ee
    · exact half BF Bdy bf (fun c d hc hd ed => decrease c d hc hd (.inr (.inr ed))) hp hq ee
  obtain ⟨E,env⟩ := V.map_space V.omega U
  obtain ⟨D,nodes⟩ := V.cartesian Pack E
  obtain ⟨Rank,rank,read⟩ := frozen_packet_rank nodes prk
  obtain ⟨A,aa⟩ := frozen_global_packet_atoms V D EL ER ML MR Mk Par Var Global
  obtain ⟨Q,hq⟩ := sharp_quantifier_mask V D BF
  obtain ⟨L,hL⟩ := sharp_bounded_lift D LF
  obtain ⟨R,hR⟩ := sharp_bounded_lift D RF
  obtain ⟨H,body⟩ := frozen_body_graph (V:=V) D BF U
  have hH := sharp_rel_bound body
  have readH := body.2
  have rm (c g p : V.obj) (hp : V.mem p D) (e : p = V.ordered c g) :
      V.mem c Pack ∧ V.app Rank p = V.app PK c := by
    obtain ⟨b,t,hb,ht,eq⟩ := (nodes _).mp hp
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans eq)
    exact ⟨hb,e.symm ▸ read c g hb ht⟩
  have lower (p q c c' g t : V.obj) (hp : V.mem p D) (hq : V.mem q D)
      (e : p = V.ordered c g) (e' : q = V.ordered c' t)
      (edge : V.atPair LF c c' ∨ V.atPair RF c c' ∨ V.atPair BF c c') :
      V.mem q D ∧ V.mem (V.app Rank q) (V.app Rank p) := by
    obtain ⟨hc,hp'⟩ := rm c g p hp e
    obtain ⟨hc',hq'⟩ := rm c' t q hq e'
    rw [hp',hq']
    exact ⟨hq,smaller c c' hc hc' edge⟩
  have ch : sharpChildren V D Rank L R H := by
    intro p q hp e
    rcases e with l|r|h
    · have hq := (sharp_rel_bound hL p q l).2
      obtain ⟨c,c',g,a,b,f⟩ := (hL.2 p q hp hq).mp l
      exact lower p q c c' g g hp hq a b (.inl f)
    · have hq := (sharp_rel_bound hR p q r).2
      obtain ⟨c,c',g,a,b,f⟩ := (hR.2 p q hp hq).mp r
      exact lower p q c c' g g hp hq a b (.inr (.inl f))
    · have hq := (hH p q h).2
      obtain ⟨c,c',g,t,_,a,b,f,_,_⟩ := (readH p q hp hq).mp h
      exact lower p q c c' g t hp hq a b (.inr (.inr f))
  obtain ⟨S,ss⟩ := sharp_internal_tarski (A := A) (Q := Q) rank ch
  exact ⟨S,LF,RF,BF,E,D,A,L,R,Q,H,lf,rf,bf,env,nodes,aa,hL,hR,hq,
    fun p q _ e => (hH p q e).2,readH,ss⟩

/-- One genuine evaluator for the full Cartesian stock at any H.
All internal arities and all names use this same table. -/
theorem frozen_global_exists
    {P Raw Names Codes EL ER ML MR Mk Fl Fr Bdy : V.obj}
    (sy : Frame.Syntax V P Raw) (prod : V.Product Raw Names Codes)
    (rd : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy)
    (H Par Var Global : V.obj) :
    ∃ S, FrozenGlobal V H Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S := by
  obtain ⟨K,k,smaller⟩ := frozen_root_rank sy rd
  exact frozen_global_of_rank prod k smaller

end IU13B1.RankClock.Rule5.Scope
