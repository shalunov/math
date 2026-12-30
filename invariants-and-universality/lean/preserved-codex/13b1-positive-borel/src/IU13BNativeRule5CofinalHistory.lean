import IU13BNativeRule5Cofinal
import IU13BNativeRule5SignedBank
import IU13BNativeRule5DcpBank

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Choose one actual signed bank for the shorter arity, before all
thresholds. Every earlier domain and the entire full alphabet fit
below the chosen critical point. The original Woodin hypothesis supplies
an inaccessible support and strength at its third successor for each i. -/
theorem cofinal_dcp_history
    {δ H Raw Names Pack Pool Hist Length Prev Subtypes Dom Types hist rankX F Free q : V.obj}
    (S h : V.obj) (wood : Woodin V δ) (lev : levels V δ H)
    (rawδ : V.mem Raw (V.app H δ)) (prod : V.Product Raw Names Pack)
    (names : ∀ m, V.mem m Names → ∃ D, V.sub D V.omega ∧ V.Map m D Pool)
    (lengths : V.Map Length Hist V.omega) (hh : V.mem hist Hist)
    (dm : V.Map Dom Types δ)
    (sm : V.Map (V.app Subtypes hist) (V.app Length hist) Types)
    (prev : V.app Length hist ≠ V.empty → V.mem (V.app Prev hist) Types)
    (xd : V.mem rankX δ)
    (lift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i)
    (qw : V.mem q V.omega) :
    ∃ L B R P Lq Bq Truth Cut Signed,
      V.Map L δ (V.power Pack) ∧ V.Map B δ (V.power Pack) ∧
      (∀ i, V.mem i δ → ∀ p, V.mem p (V.app L i) ↔
        V.mem p Pack ∧ ordinaryFrozenLanguagePair V (V.app H i) i p) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app L i) S h (V.app B i)) ∧
      V.sub R Raw ∧ V.Product R Names P ∧
      (∀ p, V.mem p P ↔ V.mem p Pack ∧ Rule5FreeInPrefix V Free p q) ∧
      V.Map Lq δ (V.power P) ∧ V.Map Bq δ (V.power P) ∧
      (∀ i, V.mem i δ →
        (∀ p, V.mem p (V.app Lq i) ↔ V.mem p (V.app L i) ∧ Rule5FreeInPrefix V Free p q) ∧
        (∀ p, V.mem p (V.app Bq i) ↔ V.mem p (V.app B i) ∧ Rule5FreeInPrefix V Free p q)) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app Lq i) S h (V.app Bq i)) ∧
      (∀ p i, V.mem (V.ordered p i) Truth ↔
        V.mem i δ ∧ V.mem p (V.app Lq i) ∧ V.atPair S p h) ∧
      (∀ p, V.mem p Cut ↔ V.mem p P ∧ V.mem p (V.app H δ)) ∧
      FrozenTags V Cut Truth V.empty V.one Signed ∧ V.sub Signed (V.app H δ) ∧
      ∀ ζ, V.mem ζ δ →
        ∃ τ W, V.mem ζ τ ∧ V.mem τ δ ∧ Inaccessible V τ ∧
          StrongBelow V δ Signed τ ∧ levels V τ W ∧ V.mem Raw (V.app W τ) ∧
          ((V.app Length hist = V.empty ∧ V.mem rankX τ) ∨
            (V.app Length hist ≠ V.empty ∧
              ∃ d, V.atPair Dom (V.app Prev hist) d ∧ V.mem d τ)) ∧
          (∀ l, V.mem l (V.app Length hist) →
            ∃ d, V.atPair Dom (V.app (V.app Subtypes hist) l) d ∧ V.mem d τ) ∧
          V.mem (V.app L τ) (V.app H δ) ∧ V.mem (V.app B τ) (V.app H δ) ∧
          (∀ b, V.sub b (V.app B τ) → V.mem (token V τ q b) (V.app H δ)) ∧
          V.mem (V.app Lq τ) (V.app H δ) ∧ V.mem (V.app Bq τ) (V.app H δ) ∧
          ∀ i, V.mem i δ → ∃ α,
            V.mem i α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
            V.mem (V.succ (V.succ (V.succ α))) δ ∧
            Strength V δ Signed τ (V.succ (V.succ (V.succ α))) := by
  have ha := wood.1
  have od := ha.1.1
  obtain ⟨L,B,_,_,_,lm,bm,full,truth,_⟩ := native_registered_signed_bank S h Pack ha lev
  obtain ⟨R,P,sub,pr,cut⟩ := dcp_packet_product prod lift q
  obtain ⟨Lq,Bq,Truth,Cut,Signed,ls,bs,part,small,rows,oldcut,tags,bounds⟩ :=
    native_registered_signed_bank S h P ha lev
  have agree := dcp_bank_rows (V := V) (S := S) (h := h)
    (allowed := fun i p => ordinaryFrozenLanguagePair V (V.app H i) i p)
    (L := L) (B := B) (Lq := Lq) (Bq := Bq) cut full part truth small
  have rawSub := lev.trans od (at_top _ _) _ rawδ
  obtain ⟨_,_,bank⟩ := bounds (fun i id =>
    native_packet_bounded_with_unbounded_names ha lev id (fun _ x => rawSub _ (sub _ x))
      pr names (part _ id))
  refine ⟨L,B,R,P,Lq,Bq,Truth,Cut,Signed,lm,bm,full,truth,sub,pr,cut,ls,bs,agree,
    small,rows,oldcut,tags,bank,?_⟩
  intro ζ zd
  obtain ⟨r,rd,rsub⟩ := (lev.2 _ (at_top _ _) _).mp rawδ
  obtain ⟨z,zδ,zz,rz⟩ := IU13B1.Dom.above_both ha zd rd
  obtain ⟨b,bd,zb,read⟩ := native_rule5_above_history_bound ha lengths hh dm sm prev xd zδ
  obtain ⟨τ,bt,td,ht,strong⟩ := native_actual_cofinal_woodin_bank wood lev bank bd
  obtain ⟨growth,earlier⟩ := read _ td bt
  obtain ⟨W,wt⟩ := lev.restrict od td
  have tr := od.2.1 _ td
  have rawT : V.mem Raw (V.app H τ) :=
    (lev.2 _ (below_top td) _).mpr ⟨r,tr _ (tr _ bt _ zb) _ rz,rsub⟩
  have rwT : V.mem Raw (V.app W τ) := (lev.agree wt od (below_top td) (at_top _ _)) ▸ rawT
  obtain ⟨α,ta,ad,a,_⟩ := native_actual_cofinal_woodin_bank wood lev bank td
  have subα : V.sub Raw (V.app H α) :=
    fun _ x => lev.mono od (below_top ad) ta _ (lev.trans od (below_top td) _ rawT _ x)
  obtain ⟨lδ,bδ⟩ := full_row_custody a lev od ad ta subα prod names (full _ td) (truth _ td)
  have lqδ := rank_subset_mem lev lδ (show V.sub (V.app Lq τ) (V.app L τ) from
    fun p x => (((agree _ td).1 p).mp x).1)
  have bqδ := rank_subset_mem lev bδ (show V.sub (V.app Bq τ) (V.app B τ) from
    fun p x => (((agree _ td).2 p).mp x).1)
  refine ⟨τ,W,tr _ (tr _ bt _ zb) _ zz,td,ht,strong,wt,rwT,growth,earlier,
    lδ,bδ,?_,lqδ,bqδ,?_⟩
  · intro x sb
    have succ := inaccessible_no_last_rank ha
    have ar := lev.ordinals od (at_top _ _) _ (od.1 _ ha.2.1 _ (V.laws.infinity.1.2 _ qw))
    exact rank_limit_closed_ordered lev od succ (lev.ordinals od (at_top _ _) _ td)
      (rank_limit_closed_ordered lev od succ ar (rank_subset_mem lev bδ sb))
  · intro i id
    obtain ⟨c,cd,ic,tc⟩ := IU13B1.Dom.above_both ha id td
    obtain ⟨α',cl,ld,hl,_⟩ := native_actual_cofinal_woodin_bank wood lev bank cd
    have tl := hl.1.1.1 _ cl _ tc
    have succ := inaccessible_no_last_rank ha
    have high := succ _ (succ _ (succ _ ld))
    exact ⟨α',hl.1.1.1 _ cl _ ic,ld,tl,hl,high,strong _
      (below_top (below_top (below_top tl))) high⟩

end IU13B1.RankClock.Rule5
