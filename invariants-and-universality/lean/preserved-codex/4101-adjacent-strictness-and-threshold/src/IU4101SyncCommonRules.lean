import IU4101SyncCommonTrace
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce.Ground
open IU4102 IU4103
universe u
variable {V : Type u} [Membership V V]
set_option maxHeartbeats 3000000

def Surveyed (w a L P G Q J K T U X Y F D : V) : Prop :=
  ∀ i x y, i ∈ a → x ∈ w → y ∈ w → ∃ p q, p ∈ F ∧ q ∈ D ∧
    Survey w L P G Q J K T U X Y i x y p q

def Probed (w a P G Q J K T X Y F D : V) : Prop :=
  ∀ i x y, i ∈ a → x ∈ w → y ∈ w → ∃ p q, p ∈ F ∧ q ∈ D ∧
    Probe P G Q J K T X Y i x y p q

variable {w a L K B i P G T X Q J U Y p q x y j F D : V}

theorem No.excludes (no : No P G T x y p) (fil : DirectedFilter P G F)
    (dn : PositiveDown P G T) (pf : p ∈ F) : ¬ ∃ r, r ∈ F ∧ rel T x y r := by
  rintro ⟨r,rf,v⟩
  obtain ⟨s,sf,sp,sr⟩ := fil.2 p r pf rf
  exact no.2 s ⟨fil.1 _ sf,sp⟩ (dn x y r s (fil.1 _ rf) ⟨fil.1 _ sf,sr⟩ v)

theorem Off.excludes (off : Off P G Q J X Y i x y p q)
    (l : Side w a L K w B P G T X) (m : Side w a L K w B Q J U Y)
    (lf : DirectedFilter P G F) (mf : DirectedFilter Q J D) (pf : p ∈ F) (qd : q ∈ D) :
    ¬ HitCommon X Y F D i x y := by
  rintro ⟨r,s,rf,sd,c⟩
  obtain ⟨t,tf,tp,tr⟩ := lf.2 p r pf rf
  obtain ⟨u,ud,uq,us⟩ := mf.2 q s qd sd
  exact off t u ⟨lf.1 _ tf,tp⟩ ⟨mf.1 _ ud,uq⟩
    (c.down l m ⟨lf.1 _ tf,tr⟩ ⟨mf.1 _ ud,us⟩)

theorem Blocked.excludes (blk : Blocked P G Q J K X Y i x y p q)
    (l : Side w a L K w B P G T X) (m : Side w a L K w B Q J U Y)
    (lf : DirectedFilter P G F) (mf : DirectedFilter Q J D) (pf : p ∈ F) (qd : q ∈ D) :
    ¬ ∃ k v, rel K y k v ∧ HitCommon X Y F D i x v := by
  rintro ⟨k,v,kv,h⟩
  have o : Off P G Q J X Y i x v p q := fun r s pr qs c => blk r s pr qs ⟨k,v,kv,c⟩
  exact o.excludes l m lf mf pf qd h

theorem Probed.bits (pr : Probed w a Q J P G K U Y X D F)
    (H : ZF V) (tree : Tree w a L K w B)
    (l : Side w a L K w B P G T X) (m : Side w a L K w B Q J U Y)
    (lf : DirectedFilter P G F) (mf : DirectedFilter Q J D)
    (ia : i ∈ a) (xw : x ∈ w) (yw : y ∈ w) (z : void i)
    (c : HitCommon X Y F D i x y) (b : V) (bw : b ∈ w) :
    (∃ r, r ∈ F ∧ rel T x b r) → ∃ s, s ∈ D ∧ rel U y b s := by
  rintro ⟨r,rf,h⟩
  obtain ⟨p,q,pf,qd,c⟩ := c
  obtain ⟨s,_,sd,_,d,_⟩ := pr i y b ia yw bw
  rcases d with v|n
  · exact ⟨s,sd,v⟩
  obtain ⟨u,uf,up,ur⟩ := lf.2 p r pf rf
  obtain ⟨v,vd,vq,vs⟩ := mf.2 q s qd sd
  exact ((common_zero H tree ia l m xw yw (lf.1 _ pf) (mf.1 _ qd) z).mp c
    b u v bw ⟨lf.1 _ uf,up⟩ ⟨mf.1 _ vd,vq⟩).1
      (l.hits x b r u (lf.1 _ rf) ⟨lf.1 _ uf,ur⟩ h) (n.down m.frame ⟨mf.1 _ vd,vs⟩) |>.elim

theorem Probed.child (pr : Probed w a P G Q J K T X Y F D)
    (H : ZF V) (tree : Tree w a L K w B)
    (l : Side w a L K w B P G T X) (m : Side w a L K w B Q J U Y)
    (lf : DirectedFilter P G F) (mf : DirectedFilter Q J D)
    (ia : i ∈ a) (xw : x ∈ w) (yw : y ∈ w) (ji : succ j i)
    (c : HitCommon X Y F D i x y) (n u : V) (nu : rel K x n u) :
    ∃ k v, rel K y k v ∧ HitCommon X Y F D j u v := by
  obtain ⟨p,q,pf,qd,c⟩ := c
  have uw : u ∈ w := by
    obtain ⟨g,xg,gu⟩ := nu
    exact (tree.branch.2 x g xg).2 n u gu
  obtain ⟨r,s,rf,sd,_,d⟩ := pr j u y (tree.height.1 i ia j (succMem ji)) uw yw
  rcases d with ⟨k,v,kv,t⟩|blk
  · exact ⟨k,v,kv,r,s,rf,sd,t⟩
  obtain ⟨t,tf,tp,tr⟩ := lf.2 p r pf rf
  obtain ⟨v,vd,vq,vs⟩ := mf.2 q s qd sd
  obtain ⟨k,b,z,h,kb,tz,vh,g⟩ := ((common_succ H tree ia l m xw yw
    (lf.1 _ pf) (mf.1 _ qd) ji).mp c).1 n u t v nu ⟨lf.1 _ tf,tp⟩ ⟨mf.1 _ vd,vq⟩
  have rt : Cone P G r t := ⟨lf.1 _ tf,tr⟩
  have sv : Cone Q J s v := ⟨mf.1 _ vd,vs⟩
  exact (blk z h (rt.trans tz l.frame (lf.1 _ rf)) (sv.trans vh m.frame (mf.1 _ sd))
    ⟨k,b,kb,g⟩).elim

theorem Surveyed.rules (h : Surveyed w a L P G Q J K T U X Y F D)
    (H : ZF V) (tree : Tree w a L K w B)
    (l : Side w a L K w B P G T X) (m : Side w a L K w B Q J U Y)
    (lf : DirectedFilter P G F) (mf : DirectedFilter Q J D) :
    HitRules w a L K T U X Y F D := by
  have f : Probed w a P G Q J K T X Y F D := by
    intro i x y ia xw yw
    obtain ⟨p,q,pf,qd,probe,_⟩ := h i x y ia xw yw
    exact ⟨p,q,pf,qd,probe⟩
  have g : Probed w a Q J P G K U Y X D F := by
    intro i y x ia yw xw
    obtain ⟨p,q,pf,qd,_,probe,_⟩ := h i x y ia xw yw
    exact ⟨q,p,qd,pf,probe⟩
  constructor
  · intro i x y ia xw yw z
    constructor
    · intro c b bw
      exact ⟨g.bits H tree l m lf mf ia xw yw z c b bw,
        f.bits H tree m l mf lf ia yw xw z c.symm b bw⟩
    intro bits
    obtain ⟨p,q,pf,qd,_,_,test⟩ := h i x y ia xw yw
    rcases test with c|⟨_,b,bw,v⟩|⟨j,ji,_⟩|⟨il,_⟩
    · exact ⟨p,q,pf,qd,c⟩
    · rcases v with ⟨pos,no⟩|⟨no,pos⟩
      · exact (no.excludes mf m.hits qd ((bits b bw).mp ⟨p,pf,pos⟩)).elim
      · exact (no.excludes lf l.hits pf ((bits b bw).mpr ⟨q,qd,pos⟩)).elim
    · exact (z j (succMem ji)).elim
    · exact (il.1 z).elim
  · intro i x y j ia xw yw ji
    constructor
    · intro c
      refine ⟨f.child H tree l m lf mf ia xw yw ji c,fun k v kv => ?_⟩
      obtain ⟨n,u,nu,t⟩ := g.child H tree m l mf lf ia yw xw ji c.symm k v kv
      exact ⟨n,u,nu,t.symm⟩
    rintro ⟨left,right⟩
    obtain ⟨p,q,pf,qd,_,_,test⟩ := h i x y ia xw yw
    rcases test with c|⟨z,_⟩|⟨j',sj,d⟩|⟨il,_⟩
    · exact ⟨p,q,pf,qd,c⟩
    · exact (z j (succMem ji)).elim
    · have e := predEq H sj ji
      subst j'
      rcases d with ⟨n,u,nu,b⟩|⟨k,v,kv,b⟩
      · exact (b.excludes l m lf mf pf qd (left n u nu)).elim
      · obtain ⟨n,u,nu,t⟩ := right k v kv
        exact (b.excludes m l mf lf qd pf ⟨n,u,nu,t.symm⟩).elim
    · exact (il.2 ⟨j,ji⟩).elim
  · intro i x y ia xw yw il
    constructor
    · rintro ⟨p,q,pf,qd,c⟩ n j u v nj nu nv
      exact ⟨p,q,pf,qd,(common_limit H tree ia l m xw yw (lf.1 _ pf) (mf.1 _ qd) il).mp
        c n j u v nj nu nv⟩
    intro all
    obtain ⟨p,q,pf,qd,_,_,test⟩ := h i x y ia xw yw
    rcases test with c|⟨z,_⟩|⟨j,ji,_⟩|⟨_,n,j,u,v,nj,nu,nv,d⟩
    · exact ⟨p,q,pf,qd,c⟩
    · exact (il.1 z).elim
    · exact (il.2 ⟨j,ji⟩).elim
    · exact (d.excludes l m lf mf pf qd (all n j u v nj nu nv)).elim

end IU4101CodedForce.Ground
