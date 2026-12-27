import IU13BDyFamily

/-! The endpoints of every complementary gap belong to the closed set. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

def Hole (M : ZFCModel.{u}) (o K a b : M.obj) :=
  M.mem a K ∧ M.mem b K ∧ M.atPair o a b ∧
    ∀ z, M.mem z K → M.atPair o a z → ¬ M.atPair o z b

theorem gaps (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (sg : Segment M L.X L.order L.z L.o I) (h : Closed M L.X t K)
    (z : M.mem L.z K) (o : M.mem L.o K) (mx : M.mem x I) (nx : ¬ M.mem x K) :
    ∃ a b, Hole M L.order K a b ∧ L.lt a x ∧ L.lt x b := by
  obtain ⟨xx,zx,xo⟩ := (sg _).mp mx
  obtain ⟨U,u',p'⟩ := h.2
  obtain ⟨A,d⟩ := M.cut K (push x (M.env L.order))
    (fun t => t 0 = t 1 ∨ M.atPair (t 2) (t 0) (t 1)) (by int16410)
  obtain ⟨B,e⟩ := M.cut K (push x (M.env L.order))
    (fun t => t 1 = t 0 ∨ M.atPair (t 2) (t 1) (t 0)) (by int16410)
  change ∀ y, M.mem y A ↔ M.mem y K ∧ L.le y x at d
  change ∀ y, M.mem y B ↔ M.mem y K ∧ L.le x y at e
  have sa : M.sub A L.X := fun _ m => h.1 _ ((d _).mp m).1
  have sb : M.sub B L.X := fun _ m => h.1 _ ((e _).mp m).1
  have ax (y) (m : M.mem y A) := ((d _).mp m).2
  have xb (y) (m : M.mem y B) := ((e _).mp m).2
  obtain ⟨a,ma,low,least⟩ := l.complete A sa ⟨_,(d _).mpr ⟨z,zx⟩⟩ ⟨x,xx,ax⟩
  obtain ⟨b,mb,high,most⟩ := infimum l sb ⟨_,(e _).mpr ⟨o,xo⟩⟩ ⟨x,xx,xb⟩
  have ak : M.mem a K := by
    apply Classical.byContradiction
    intro no
    obtain ⟨p,q,mp,_,pa,aq,t'⟩ := ((top _).mp u').2 _ ((p' _).mpr ⟨ma,no⟩)
    refine not_back l pa (least p mp ?_)
    intro y my
    exact to_left l (sa _ my) mp (fun py => ((p' _).mp
      (t' _ (sa _ my) py (weak_strict l (low _ my) aq))).2 ((d _).mp my).1)
  have bk : M.mem b K := by
    apply Classical.byContradiction
    intro no
    obtain ⟨p,q,_,mq,pb,bq,t'⟩ := ((top _).mp u').2 _ ((p' _).mpr ⟨mb,no⟩)
    refine not_back l bq (most q mq ?_)
    intro y my
    exact to_left l mq (sb _ my) (fun yq => ((p' _).mp
      (t' _ (sb _ my) (strict_weak l pb (high _ my)) yq)).2 ((e _).mp my).1)
  have ax' := (least _ xx ax).resolve_left (fun r' => nx (r' ▸ ak))
  have xb' := (most _ xx xb).resolve_left (fun r' => nx (r'.symm ▸ bk))
  refine ⟨a,b,⟨ak,bk,chain_lt l ax' xb',?_⟩,ax',xb'⟩
  intro y my ay yb
  by_cases xy : L.lt x y
  · exact not_back l yb (high _ ((e _).mpr ⟨my,.inr xy⟩))
  · exact not_back l ay (low _ ((d _).mpr ⟨my,to_left l (h.1 _ my) xx xy⟩))

theorem hole_unique (l : L.Valid) (m : Hole M L.order K a b) (n : Hole M L.order K c d)
    (ad : L.lt a d) (cb : L.lt c b) : a = c ∧ b = d := by
  obtain ⟨ma,mb⟩ := less l (show L.lt a b from m.2.2.1)
  obtain ⟨mc,md⟩ := less l (show L.lt c d from n.2.2.1)
  exact ⟨anti l (to_left l ma mc (fun ca => n.2.2.2 a m.1 ca ad))
    (to_left l mc ma (fun ac => m.2.2.2 c n.1 ac cb)),
    anti l (to_left l mb md (fun db => m.2.2.2 d n.2.1 ad db))
    (to_left l md mb (fun bd => n.2.2.2 b m.2.1 cb bd))⟩

theorem between_unit (l : L.Valid) (sg : Segment M L.X L.order L.z L.o I)
    (mp : M.mem p I) (mq : M.mem q I) (my : M.mem y L.X) (b' : Between L p q y) : M.mem y I := by
  obtain ⟨_,a',b''⟩ := (sg _).mp mp
  obtain ⟨_,c',d'⟩ := (sg _).mp mq
  rcases b' with ⟨m,n⟩|⟨m,n⟩
  · exact (sg _).mpr ⟨my,upto l a' m,upto l n d'⟩
  · exact (sg _).mpr ⟨my,upto l c' m,upto l n b''⟩

def Joined (L : Line M) (K f g : M.obj) :=
  (∀ x, M.mem x K → M.app g x = M.app f x) ∧
    ∀ a b, Hole M L.order K a b →
      ∃ h, Chord L a b (M.app f a) (M.app f b) h ∧
        ∀ x, L.lt a x → L.lt x b → M.app g x = M.app h x

theorem join (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (sg : Segment M L.X L.order L.z L.o I) (h : Closed M L.X t K)
    (ki : M.sub K I) (z : M.mem L.z K) (o : M.mem L.o K) (m : M.Map f K I) :
    ∃ g, M.Map g I I ∧ Joined L K f g := by
  obtain ⟨H,_,_,mh,v'⟩ := family l m (fun _ n => ((sg _).mp n).1)
  obtain ⟨R,r'⟩ := M.relate I I (push L.order (push K (push f (M.env H))))
    (fun t => M.atPair (t 4) (t 0) (t 1) ∨ ∃ a b h, Hole M (t 2) (t 3) a b ∧
      M.atPair (t 2) a (t 0) ∧ M.atPair (t 2) (t 0) b ∧ TableAt M (t 5) a b h ∧
      M.atPair h (t 0) (t 1)) (by unfold Hole TableAt; int16410)
  change M.Rel I I R (fun x y => M.atPair f x y ∨ ∃ a b h, Hole M L.order K a b ∧
    L.lt a x ∧ L.lt x b ∧ TableAt M H a b h ∧ M.atPair h x y) at r'
  obtain ⟨g,w,k⟩ := select r' fun x hx => by
    by_cases n : M.mem x K
    · exact ⟨_,(m.2 _ n).1,.inl (m.2 _ n).2⟩
    obtain ⟨a,b,q',ax,xb⟩ := gaps l top sg h z o hx n
    have j' := v' _ _ q'.1 q'.2.1 q'.2.2.1
    obtain ⟨u,t'⟩ := j'.1
    have p' := j'.2 _ t'
    have e := p'.1.2 _ (less l ax).2
    exact ⟨_,between_unit l sg (m.2 _ q'.1).1 (m.2 _ q'.2.1).1 e.1 (p'.2.2.2.2 _ ax xb),
      .inr ⟨_,_,_,q',ax,xb,t',e.2⟩⟩
  refine ⟨g,w,?_,?_⟩
  · intro x hx
    rcases k _ (ki _ hx) with p'|⟨_,_,_,q',ax,xb,_⟩
    · exact (map_at m p').symm
    · exact (q'.2.2.2 _ hx ax xb).elim
  intro a b a'
  have j' := v' _ _ a'.1 a'.2.1 a'.2.2.1
  obtain ⟨u,t'⟩ := j'.1
  have u' := j'.2 _ t'
  refine ⟨u,u',?_⟩
  intro x ax xb
  have ix := between_unit l sg (ki _ a'.1) (ki _ a'.2.1) (less l ax).2
    (.inl ⟨.inr ax,.inr xb⟩)
  rcases k _ ix with p'|⟨c,d,v,q',cx,xd,y,e⟩
  · exact (a'.2.2.2 _ (pair_domain m p').1 ax xb).elim
  obtain ⟨rfl,rfl⟩ := hole_unique l a' q' (chain_lt l ax xd) (chain_lt l cx xb)
  obtain ⟨_,rfl,ht⟩ := t'
  obtain ⟨_,rfl,hy⟩ := y
  have eq := (map_at mh ht).symm.trans (map_at mh hy)
  subst v
  exact (map_at u'.1 e).symm

end IU13B.ModelBT.Line.Dyad
