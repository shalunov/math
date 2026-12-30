import IU13BNativeRule5ParseRegistry
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5.Scope
open HistoryMark _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}}
  {U H Raw Names Codes E D EL ER ML MR Mk Par Var Global S c m g : V.obj}

theorem frozen_target {A B R x y : V.obj} {T : V.obj → V.obj → Prop}
    (rel : V.Rel A B R T) (hit : V.atPair R x y) : V.mem y B := by
  obtain ⟨_,_,_,yb,eq⟩ := rel.1 _ hit
  exact (ordered_inj (M:=V) eq).2.symm ▸ yb

theorem frozen_product {A B D x y : V.obj} (prod : V.Product A B D)
    (h : V.mem (V.ordered x y) D) : V.mem x A ∧ V.mem y B := by
  obtain ⟨_,_,xa,yb,eq⟩ := (prod _).mp h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  exact ⟨xa,yb⟩

theorem frozen_operand {A t a : V.obj} (tr : V.isTrans U)
    (ru : V.sub Raw U) (cr : V.mem c Raw)
    (rel : V.Rel Raw V.omega A (fun x y => rootOperand V x t y)) :
    V.atPair A c a ↔ V.mem a V.omega ∧ OperandAt V U c t a := by
  have read := operand_at_iff tr (ru _ cr) t a
  exact ⟨fun x => ⟨frozen_target rel x,read.mpr ((rel.2 _ _ cr (frozen_target rel x)).mp x)⟩,
    fun ⟨aw,o⟩ => (rel.2 _ _ cr aw).mpr (read.mp o)⟩

theorem frozen_atomic_iff (tr : V.isTrans U) (ru : V.sub Raw U) (cr : V.mem c Raw)
    (gm : V.Map g V.omega H)
    (valid : ∀ a x, V.atPair m a x ∨ V.atPair Global a x → V.mem x H)
    (el : V.Rel Raw V.omega EL (fun c a => rootOperand V c (tag V 0) a))
    (er : V.Rel Raw V.omega ER (fun c a => rootOperand V c (tag V 1) a))
    (ml : V.Rel Raw V.omega ML (fun c a => rootOperand V c (tag V 2) a))
    (mr : V.Rel Raw V.omega MR (fun c a => rootOperand V c (tag V 3) a))
    (mk : V.Rel Raw V.omega Mk (fun c a => rootOperand V c (tag V 4) a)) :
    globalFrozenAtomic V EL ER ML MR Mk Par Var Global m c g ↔
      DirectAtomic V U H (tag V 2) (tag V 3) (tag V 4) Par Var Global m g c := by
  have read {N : V.obj} (u : frozenNameUnion V m Global N) (i x : V.obj) :
      frozenRead V Var N g i x ↔ Read V Var m Global g i x :=
    or_congr Iff.rfl (u _)
  have bound {a x : V.obj} (h : Read V Var m Global g a x) : V.mem x H :=
    h.elim (fun ⟨_,_,r⟩ => (pair_domain gm r).2) (valid a x)
  constructor
  · rintro ⟨N,u,(⟨i,j,x,l,r,a,b⟩|⟨i,j,x,y,l,r,a,b,h⟩|⟨i,x,o,a,h⟩)⟩
    · obtain ⟨iw,lo⟩ := (frozen_operand tr ru cr el).mp l
      obtain ⟨jw,ro⟩ := (frozen_operand tr ru cr er).mp r
      have ax := (read u _ _).mp a
      exact .inl ⟨i,iw,j,jw,x,bound ax,x,bound ax,lo,ro,ax,(read u _ _).mp b,rfl⟩
    · obtain ⟨iw,lo⟩ := (frozen_operand tr ru cr ml).mp l
      obtain ⟨jw,ro⟩ := (frozen_operand tr ru cr mr).mp r
      have ax := (read u _ _).mp a
      have by' := (read u _ _).mp b
      exact .inr (.inl ⟨i,iw,j,jw,x,bound ax,y,bound by',lo,ro,ax,by',h⟩)
    · obtain ⟨iw,op⟩ := (frozen_operand tr ru cr mk).mp o
      have ax := (read u _ _).mp a
      exact .inr (.inr ⟨i,iw,x,bound ax,op,ax,h⟩)
  · intro a
    obtain ⟨N,u⟩ := frozen_name_union_exists V m Global
    refine ⟨N,u,?_⟩
    rcases a with ⟨i,iw,j,jw,x,_,_,_,l,r,a,b,rfl⟩|⟨i,iw,j,jw,x,_,y,_,l,r,a,b,h⟩|⟨i,iw,x,_,o,a,h⟩
    · exact .inl ⟨i,j,_,(frozen_operand tr ru cr el).mpr ⟨iw,l⟩,
        (frozen_operand tr ru cr er).mpr ⟨jw,r⟩,(read u _ _).mpr a,(read u _ _).mpr b⟩
    · exact .inr (.inl ⟨i,j,x,y,(frozen_operand tr ru cr ml).mpr ⟨iw,l⟩,
        (frozen_operand tr ru cr mr).mpr ⟨jw,r⟩,(read u _ _).mpr a,(read u _ _).mpr b,h⟩)
    · exact .inr (.inr ⟨i,x,(frozen_operand tr ru cr mk).mpr ⟨iw,o⟩,(read u _ _).mpr a,h⟩)

theorem frozen_packet_iff {R X t : V.obj}
    (tr : V.isTrans U) (ru : V.sub Raw U) (prod : V.Product Raw Names Codes)
    (cr : V.mem c Raw) (mn : V.mem m Names)
    (rel : V.Rel Raw Raw R (fun x y => rootChild V x t y))
    (lift : V.Rel Codes Codes X (frozenPacketEdge V R)) (b : V.obj) :
    V.atPair X (V.ordered c m) b ↔
      ∃ d, V.mem d Raw ∧ b = V.ordered d m ∧ ChildAt V U c t d := by
  have pc := (prod _).mpr ⟨_,_,cr,mn,rfl⟩
  constructor
  · intro hit
    obtain ⟨x,d,n,eq,rfl,rd⟩ := (lift.2 _ _ pc (frozen_target lift hit)).mp hit
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    have dr := frozen_target rel rd
    exact ⟨_,dr,rfl,(child_at_iff tr (ru _ cr) (ru _ dr) _).mpr ((rel.2 _ _ cr dr).mp rd)⟩
  · rintro ⟨d,dr,rfl,rd⟩
    exact (lift.2 _ _ pc ((prod _).mpr ⟨_,_,dr,mn,rfl⟩)).mpr
      ⟨_,_,_,rfl,rfl,(rel.2 _ _ cr dr).mpr ((child_at_iff tr (ru _ cr) (ru _ dr) _).mp rd)⟩

theorem frozen_branch_iff {R X L t : V.obj}
    (tr : V.isTrans U) (ru : V.sub Raw U) (prod : V.Product Raw Names Codes)
    (nodes : V.Product Codes E D) (cr : V.mem c Raw) (mn : V.mem m Names) (ge : V.mem g E)
    (rel : V.Rel Raw Raw R (fun x y => rootChild V x t y))
    (lift : V.Rel Codes Codes X (frozenPacketEdge V R))
    (left : V.Rel D D L (fun p q => ∃ a b e, p = V.ordered a e ∧ q = V.ordered b e ∧ V.atPair X a b))
    (b : V.obj) :
    V.atPair L (V.ordered (V.ordered c m) g) b ↔
      ∃ d, V.mem d Raw ∧ b = V.ordered (V.ordered d m) g ∧ ChildAt V U c t d := by
  have pc := (prod _).mpr ⟨_,_,cr,mn,rfl⟩
  have nc := (nodes _).mpr ⟨_,_,pc,ge,rfl⟩
  have read := frozen_packet_iff tr ru prod cr mn rel lift
  constructor
  · intro hit
    obtain ⟨_,x,_,eq,rfl,edge⟩ := (left.2 _ _ nc (frozen_target left hit)).mp hit
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    obtain ⟨_,dr,rfl,rd⟩ := (read x).mp edge
    exact ⟨_,dr,rfl,rd⟩
  · rintro ⟨d,dr,rfl,rd⟩
    have nd := (nodes _).mpr ⟨_,_,(prod _).mpr ⟨_,_,dr,mn,rfl⟩,ge,rfl⟩
    exact (left.2 _ _ nc nd).mpr ⟨_,_,_,rfl,rfl,(read _).mpr ⟨_,dr,rfl,rd⟩⟩

end IU13B1.RankClock.Rule5.Scope
