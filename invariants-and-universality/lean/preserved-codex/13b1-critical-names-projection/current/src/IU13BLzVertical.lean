import IU13BLzCut

/-! At a fixed cluster abscissa, take the lower cut of eventual value
bounds along each chain, allowing restrictions to neighborhoods of x. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {L : Line M} {t b F A K x y f g V U : M.obj}

theorem full_open (l : L.Valid) (top : ∀ W, M.mem W t ↔ L.Open W) : M.mem L.X t := by
  refine (top _).mpr ⟨fun _ m => m,fun z hz => ?_⟩
  obtain ⟨⟨a,m,u⟩,⟨d,n,v⟩⟩ := neighbors l hz
  exact ⟨a,d,m,n,u,v,fun _ w _ _ => w⟩

theorem both_open (l : L.Valid) (top : ∀ W, M.mem W t ↔ L.Open W)
    (hu : M.mem U t) (hv : M.mem V t) (a : M.mem x U) (d : M.mem x V) :
    ∃ W, M.mem W t ∧ M.mem x W ∧ M.sub W U ∧ M.sub W V := by
  obtain ⟨i,j,m,n,p,q,r⟩ := ((top _).mp hu).2 _ a
  obtain ⟨i',j',m',n',p',q',r'⟩ := ((top _).mp hv).2 _ d
  have lo : ∃ z, M.mem z L.X ∧ L.lt z x ∧ ∀ y, L.lt z y → L.lt i y ∧ L.lt i' y := by
    rcases l.total _ _ m m' with h|h|h
    · subst i'
      exact ⟨_,m,p,fun _ e => ⟨e,e⟩⟩
    · exact ⟨_,m',p',fun _ e => ⟨chain_lt l h e,e⟩⟩
    · exact ⟨_,m,p,fun _ e => ⟨e,chain_lt l h e⟩⟩
  have hi : ∃ z, M.mem z L.X ∧ L.lt x z ∧ ∀ y, L.lt y z → L.lt y j ∧ L.lt y j' := by
    rcases l.total _ _ n n' with h|h|h
    · subst j'
      exact ⟨_,n,q,fun _ e => ⟨e,e⟩⟩
    · exact ⟨_,n,q,fun _ e => ⟨e,chain_lt l e h⟩⟩
    · exact ⟨_,n',q',fun _ e => ⟨chain_lt l e h,e⟩⟩
  obtain ⟨u,um,ux,s⟩ := lo
  obtain ⟨v,vm,xv,w⟩ := hi
  obtain ⟨W,hm,eq⟩ := int_open l top um vm
  refine ⟨W,hm,(eq _).mpr ⟨((top _).mp hu).1 _ a,ux,xv⟩,?_,?_⟩
  · intro z hz
    obtain ⟨z',a',b'⟩ := (eq _).mp hz
    exact r _ z' (s _ a').1 (w _ b').1
  · intro z hz
    obtain ⟨z',a',b'⟩ := (eq _).mp hz
    exact r' _ z' (s _ a').2 (w _ b').2

def VLow (M : ZFCModel.{u}) (order t F f x a : M.obj) : Prop :=
  ∃ D U, M.mem D F ∧ M.mem U t ∧ M.mem x U ∧
    ∀ z v, M.mem z D → M.mem z U → M.atPair f z v → ¬M.atPair order v a

theorem vlow_set (L : Line M) (t F f x : M.obj) :
    ∃ C, ∀ a, M.mem a C ↔ M.mem a L.X ∧ VLow M L.order t F f x a :=
  M.cut L.X (push L.order (push t (push F (push f (M.env x)))))
    (fun s => VLow M (s 1) (s 2) (s 3) (s 4) (s 5) (s 0)) (by unfold VLow; int16410)

def Vertical (M : ZFCModel.{u}) (t F f x y : M.obj) : Prop :=
  ∀ D U V, M.mem D F → M.mem U t → M.mem V t → M.mem x U → M.mem y V →
    ∃ z, M.mem z D ∧ M.mem z U ∧ M.mem (M.app f z) V

theorem vertical_limit (l : L.Valid) (top : ∀ W, M.mem W t ↔ L.Open W)
    (hf : M.Map f L.X L.X) (a : Side M L.X A K F)
    (hx : M.mem x L.X) (cl : LimitAt M t F x) (bounds : Bounded M L f F) :
    ∃ y, M.mem y L.X ∧ Vertical M t F f x y := by
  obtain ⟨C,h⟩ := vlow_set L t F f x
  obtain ⟨⟨D,p,m,p',lp⟩,⟨E,q,n,q',uq⟩⟩ := bounds
  have lo : M.mem p C := by
    refine (h _).mpr ⟨p',D,L.X,m,full_open l top,hx,?_⟩
    intro z v hz _ eq b
    rw [←map_at hf eq] at b
    exact not_back l (lp _ hz) (.inr b)
  have hi (z) (hz : M.mem z C) : L.le z q := by
    obtain ⟨r,I,U,i,u,ux,b⟩ := (h _).mp hz
    apply to_left l r q'
    intro e
    obtain ⟨S,k,c,d⟩ := a.chain I E i n
    obtain ⟨w,ws,wu⟩ := cl S U k u ux
    exact b w _ (c _ ws) wu (hf.2 _ (a.link.2.1 _ k _ ws)).2 (chain_lt l (uq _ (d _ ws)) e)
  obtain ⟨y,hy,below,above⟩ := supremum l (fun _ r => ((h _).mp r).1)
    ⟨p,lo⟩ ⟨q,q',hi⟩
  refine ⟨y,hy,?_⟩
  intro S U V k u v ux vy
  obtain ⟨c,d,_,hd,cy,yd,b⟩ := ((top _).mp v).2 y vy
  obtain ⟨r,hr,cr⟩ := below _ cy
  obtain ⟨_,I,W,i,w,wx,f'⟩ := (h _).mp hr
  obtain ⟨T,tt,ti,ts⟩ := a.chain I S i k
  obtain ⟨H,hh,xh,hw,hu⟩ := both_open l top w u wx ux
  apply Classical.byContradiction
  intro no
  refine above d yd ((h d).mpr ⟨hd,T,H,tt,hh,xh,?_⟩)
  intro z z' zt zh zz qd
  have hm := hf.2 z (a.link.2.1 T tt z zt)
  rw [←map_at hf zz] at qd
  exact no ⟨z,ts _ zt,hu _ zh,b _ hm.1
    (into_gap l hm.1 cr (f' _ _ (ti _ zt) (hw _ zh) hm.2)) qd⟩

theorem value_cluster (l : L.Valid) (top : ∀ W, M.mem W t ↔ L.Open W)
    (hf : M.Map f L.X L.X)
    (hx : M.mem x L.X) (v : Vertical M t F f x y) : Cluster M t f F y := by
  intro D V m n r
  obtain ⟨z,p,q,u⟩ := v D _ V m (full_open l top) n hx r
  exact ⟨z,p,_,(hf.2 _ q).2,u⟩

theorem pair_cluster {P T : M.obj} (tp : ∀ W, M.mem W T ↔ OpenSquare M P t W)
    (a : Side M L.X A K F) (v : Vertical M t F f x y)
    (read : ∀ z, M.mem z L.X → M.atPair g z (M.ordered z (M.app f z))) :
    Cluster M T g F (M.ordered x y) := by
  intro D V m n r
  obtain ⟨U,W,hu,hw,xu,yw,b'⟩ := ((tp _).mp n).2 _ _ r
  obtain ⟨z,p,q,u⟩ := v D _ _ m hu hw xu yw
  exact ⟨z,p,_,read z (a.link.2.1 _ m _ p),b' _ _ q u⟩

end IU13B.ModelBT.Line.Lz
