import Grid16411

/-! Group operations, invariant neighborhoods and exact weight in the K-power. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
namespace IU16411.Top
open IU16410 ZFCModel
universe u
variable {M : ZFCModel.{u}} {H P : GroupCode M} {t T B S : M.obj}

theorem Grid.group (g : Grid H P t T B S) : GroupTopology P T := by
  have p := g.point
  refine ⟨fun _ h => g.sub h,(g.span _).mpr ⟨empty_sub M _,fun x e => (M.laws.empty_spec x e).elim⟩,
    g.full,g.span.unions,g.span.closed g.base,?_,?_⟩
  · intro x y hx hy U u h
    obtain ⟨V,v,a,k⟩ := ((g.span _).mp u).2 _ h
    let L (A : M.obj) := M.mem (P.prod x y) A → ∃ D E, M.mem D T ∧ M.mem E T ∧
      M.mem x D ∧ M.mem y E ∧ ∀ l m z, M.mem l D → M.mem m E → Mult M P.mul l m z → M.mem z A
    obtain ⟨C,c⟩ := M.cut B (push (P.prod x y) (push T (push x (push y (M.env P.mul)))))
      (fun s => M.mem (s 1) (s 0) → ∃ D E, M.mem D (s 2) ∧ M.mem E (s 2) ∧
        M.mem (s 3) D ∧ M.mem (s 4) E ∧ ∀ l m z, M.mem l D → M.mem m E →
          Mult M (s 5) l m z → M.mem z (s 0)) (by unfold Mult; sets16410)
    have all (A) (ha : M.mem A B) : L A := by
      refine g.base.ind (P := L) c ?_ ?_ ?_ A ha
      · refine fun _ => ⟨_,_,g.full,g.full,hx,hy,?_⟩
        intro l m z hl hm e
        rw [(mult P hl hm).mp e]
        exact closed P hl hm
      · intro F hf hF
        obtain ⟨i,W,hi,hw,d⟩ := g.generator F hf
        have h' := (cyl p hi d (closed P hx hy)).mp hF
        rw [p.mul x y hx hy i hi] at h'
        obtain ⟨D,E,hD,hE,xd,ye,b⟩ := g.top.mul _ _ (p.ev hx hi) (p.ev hy hi) W hw h'
        obtain ⟨R,r,xr,j⟩ := g.proj i hi D hD x hx xd
        obtain ⟨Q,q,yq,o⟩ := g.proj i hi E hE y hy ye
        refine ⟨R,Q,r,q,xr,yq,?_⟩
        intro l m z hl hm e
        have ll := g.sub r _ hl
        have mm := g.sub q _ hm
        rw [(mult P ll mm).mp e]
        apply (cyl p hi d (closed P ll mm)).mpr
        rw [p.mul l m ll mm i hi]
        exact b _ _ (j l hl) (o m hm)
      · intro D E F _ _ w m n e
        obtain ⟨L,R,l,r,xl,yr,d⟩ := m ((w _).mp e).1
        obtain ⟨L',R',l',r',xl',yr',d'⟩ := n ((w _).mp e).2
        obtain ⟨I,hI,i⟩ := g.meet l l'
        obtain ⟨J,hJ,j⟩ := g.meet r r'
        exact ⟨I,J,hI,hJ,(i _).mpr ⟨xl,xl'⟩,(j _).mpr ⟨yr,yr'⟩,
          fun _ _ _ o q t => (w _).mpr ⟨d _ _ _ ((i _).mp o).1 ((j _).mp q).1 t,
            d' _ _ _ ((i _).mp o).2 ((j _).mp q).2 t⟩⟩
    obtain ⟨D,E,d,e,xd,ye,b⟩ := all V v a
    exact ⟨D,E,d,e,xd,ye,fun l m hl hm =>
      k _ (b l m _ hl hm ((mult P (g.sub d _ hl) (g.sub e _ hm)).mpr rfl))⟩
  · intro x hx U u h
    obtain ⟨V,v,a,k⟩ := ((g.span _).mp u).2 _ h
    let L (A : M.obj) := M.mem (P.inverse x) A → ∃ D, M.mem D T ∧ M.mem x D ∧
      ∀ l, M.mem l D → Visits M P.inv l A
    obtain ⟨C,c⟩ := M.cut B (push (P.inverse x) (push T (push x (M.env P.inv))))
      (fun s => M.mem (s 1) (s 0) → ∃ D, M.mem D (s 2) ∧ M.mem (s 3) D ∧
        ∀ l, M.mem l D → Visits M (s 4) l (s 0)) (by unfold Visits; sets16410)
    have all (A) (ha : M.mem A B) : L A := by
      refine g.base.ind (P := L) c ?_ ?_ ?_ A ha
      · exact fun _ => ⟨_,g.full,hx,fun _ hl => (visits P.unary hl).mpr (P.unary.2 _ hl).1⟩
      · intro F hf hF
        obtain ⟨i,W,hi,hw,d⟩ := g.generator F hf
        have h' := (cyl p hi d (P.unary.2 x hx).1).mp hF
        change M.mem (M.app (P.inverse x) i) W at h'
        rw [p.inv x hx i hi] at h'
        obtain ⟨D,hD,xd,b⟩ := g.top.inv _ (p.ev hx hi) W hw h'
        obtain ⟨R,r,xr,j⟩ := g.proj i hi D hD x hx xd
        refine ⟨R,r,xr,?_⟩
        intro l hl
        have ll := g.sub r _ hl
        apply (visits P.unary ll).mpr
        apply (cyl p hi d (P.unary.2 _ ll).1).mpr
        change M.mem (M.app (P.inverse l) i) W
        rw [p.inv l ll i hi]
        exact b _ (j _ hl)
      · intro D E F _ _ w m n e
        obtain ⟨R,r,xr,d⟩ := m ((w _).mp e).1
        obtain ⟨Q,q,xq,d'⟩ := n ((w _).mp e).2
        obtain ⟨I,hI,i⟩ := g.meet r q
        refine ⟨I,hI,(i _).mpr ⟨xr,xq⟩,?_⟩
        intro l hl
        have ll := g.sub hI _ hl
        exact (visits P.unary ll).mpr ((w _).mpr
          ⟨(visits P.unary ll).mp (d _ ((i _).mp hl).1),(visits P.unary ll).mp (d' _ ((i _).mp hl).2)⟩)
    obtain ⟨D,d,xd,b⟩ := all V v a
    exact ⟨D,d,xd,fun l hl => k _ ((visits P.unary (g.sub d _ hl)).mp (b l hl))⟩

def Stable (M : ZFCModel.{u}) (X m n V : M.obj) :=
  ∀ g x a b c, M.mem g X → M.mem x V → Mult M m g x a → M.atPair n g b → Mult M m a b c →
    M.mem c V

theorem stable {G : GroupCode M} {V : M.obj} (s : M.sub V G.carrier) :
    Stable M G.carrier G.mul G.inv V ↔
    ∀ g x, M.mem g G.carrier → M.mem x V →
      M.mem (G.prod (G.prod g x) (G.inverse g)) V := by
  constructor
  · intro h g x hg hx
    exact h _ _ _ _ _ hg hx ((mult G hg (s _ hx)).mpr rfl) (G.unary.2 _ hg).2
      ((mult G (closed G hg (s _ hx)) (G.unary.2 _ hg).1).mpr rfl)
  · intro h g x a b c hg hx p q r
    rw [(mult G hg (s _ hx)).mp p,← map_at G.unary q] at r
    rw [(mult G (closed G hg (s _ hx)) (G.unary.2 _ hg).1).mp r]
    exact h g x hg hx

theorem Grid.sin (g : Grid H P t T B S) : HausdorffSIN P T := by
  have p := g.point
  refine ⟨g.group,?_,?_⟩
  · intro x y hx hy ne
    obtain ⟨i,hi,d⟩ : ∃ i, M.mem i M.K ∧ M.app x i ≠ M.app y i := by
      by_contra h
      exact ne (IU16411.ext ((p.carrier _).mp hx) ((p.carrier _).mp hy)
        fun i hi => Classical.byContradiction fun e => h ⟨i,hi,e⟩)
    obtain ⟨U,V,u,v,a,b,k⟩ := g.top.hausdorff _ _ (p.ev hx hi) (p.ev hy hi) d
    obtain ⟨W,w,xw,j⟩ := g.proj i hi U u x hx a
    obtain ⟨Z,z,yz,l⟩ := g.proj i hi V v y hy b
    exact ⟨W,Z,w,z,xw,yz,fun _ h h' => k _ (j _ h) (l _ h')⟩
  · intro U u e
    obtain ⟨W,w,a,k⟩ := ((g.span _).mp u).2 _ e
    let L (A : M.obj) := M.mem P.id A → ∃ V, M.mem V T ∧ M.mem P.id V ∧ M.sub V A ∧
      Stable M P.carrier P.mul P.inv V
    obtain ⟨C,c⟩ := M.cut B (push P.id (push T (push P.carrier (push P.mul (M.env P.inv)))))
      (fun s => M.mem (s 1) (s 0) → ∃ V, M.mem V (s 2) ∧ M.mem (s 1) V ∧ M.sub V (s 0) ∧
        Stable M (s 3) (s 4) (s 5) V) (by unfold Stable Mult; sets16410)
    have all (A) (ha : M.mem A B) : L A := by
      refine g.base.ind (P := L) c ?_ ?_ ?_ A ha
      · exact fun _ => ⟨_,g.full,P.unit_mem,fun _ h => h,
          (stable (G := P) (fun _ h => h)).mpr fun _ _ hg hx =>
            closed P (closed P hg hx) (P.unary.2 _ hg).1⟩
      · intro F hf hF
        obtain ⟨i,V,hi,v,d⟩ := g.generator F hf
        have h := (cyl p hi d P.unit_mem).mp hF
        rw [p.unit i hi] at h
        obtain ⟨D,r,m,s,inv⟩ := g.top.sin _ v h
        obtain ⟨Z,z⟩ := M.cut P.carrier (push i (M.env D))
          (fun l => Visits M (l 0) (l 1) (l 2)) (by unfold Visits; sets16410)
        change Cylinder M P.carrier i D Z at z
        have sub : M.sub Z P.carrier := fun _ h => ((z _).mp h).1
        have o : M.mem Z T := by
          apply locally_open g.group
          intro x hx
          obtain ⟨Y,y,b,j⟩ := g.proj i hi D r x (sub _ hx) ((cyl p hi z (sub _ hx)).mp hx)
          exact ⟨Y,y,b,fun _ l => (cyl p hi z (g.sub y _ l)).mpr (j _ l)⟩
        refine ⟨Z,o,(cyl p hi z P.unit_mem).mpr (by rw [p.unit _ hi]; exact m),
          fun _ l => (cyl p hi d (sub _ l)).mpr (s _ ((cyl p hi z (sub _ l)).mp l)),
          (stable (G := P) sub).mpr ?_⟩
        intro f x hf hx
        have xx := sub x hx
        have ii : M.mem (P.inverse f) P.carrier := (P.unary.2 _ hf).1
        apply (cyl p hi z (closed P (closed P hf xx) ii)).mpr
        rw [p.mul _ _ (closed P hf xx) ii _ hi,p.mul _ _ hf xx _ hi,p.inv _ hf _ hi]
        exact inv _ _ (p.ev hf hi) ((cyl p hi z xx).mp hx)
      · intro D E F _ _ n l r h
        obtain ⟨I,i,ei,si,vi⟩ := l ((n _).mp h).1
        obtain ⟨J,j,ej,sj,vj⟩ := r ((n _).mp h).2
        obtain ⟨Z,z,b⟩ := g.meet i j
        refine ⟨Z,z,(b _).mpr ⟨ei,ej⟩,fun _ t =>
          (n _).mpr ⟨si _ ((b _).mp t).1,sj _ ((b _).mp t).2⟩,?_⟩
        intro f x a d y hf hx p q r
        exact (b _).mpr ⟨vi _ _ _ _ _ hf ((b _).mp hx).1 p q r,
          vj _ _ _ _ _ hf ((b _).mp hx).2 p q r⟩
    obtain ⟨Z,z,j,s,o⟩ := all W w a
    exact ⟨Z,z,j,fun _ h => k _ (s _ h),(stable (G := P) (g.sub z)).mp o⟩

theorem Grid.weight (g : Grid H P t T B S) (w : WeightEq H t M.K) :
    WeightEq P T M.K := by
  constructor
  · obtain ⟨R,r⟩ := indexed g.size g.base.subs (g.span.opened g.base)
    refine ⟨R,?_⟩
    intro U u x _ hx
    obtain ⟨V,v,e,k⟩ := ((g.span _).mp u).2 _ hx
    obtain ⟨i,W,hi,hW,a,s,b⟩ := r _ v _ e
    exact ⟨i,W,hi,hW,a,fun _ h => k _ (s _ h),b⟩
  intro ν card lt wt
  apply w.2 ν card lt
  obtain ⟨r,hr⟩ := M.relate H.carrier P.carrier (M.env M.K)
    (fun s => ∀ i, M.mem i (s 2) → M.atPair (s 1) i (s 0)) (by sets16410)
  change M.Rel H.carrier P.carrier r (fun x y => ∀ i, M.mem i M.K → M.atPair y i x) at hr
  have total (x) (hx : M.mem x H.carrier) :
      ∃ y, M.mem y P.carrier ∧ ∀ i, M.mem i M.K → M.atPair y i x := by
    obtain ⟨f,hf,e⟩ := const_map M.K hx
    exact ⟨f,(g.point.carrier _).mpr hf,fun i hi => by rw [← e i hi]; exact (hf.2 i hi).2⟩
  obtain ⟨d,hd,k⟩ := ZFCModel.select hr total
  have ev (x) (hx : M.mem x H.carrier) (i) (hi : M.mem i M.K) : M.app (M.app d x) i = x :=
    map_at ((g.point.carrier _).mp (hd.2 _ hx).1) (k _ hx _ hi)
  have co : ContinuousOn M H.carrier t T d := by
    apply g.initial g.top.toGroupTopology hd
    intro i hi V v x hx e
    rw [ev x hx i hi] at e
    exact ⟨V,v,e,fun y hy => by rw [ev y (g.top.subsets _ v _ hy) i hi]; exact hy⟩
  obtain ⟨R,b⟩ := wt
  obtain ⟨L,l⟩ := M.relate H.carrier ν (push d (M.env R))
    (fun s => ∃ z, M.atPair (s 2) (s 0) z ∧ M.atPair (s 3) z (s 1)) (by sets16410)
  change M.Rel H.carrier ν L (fun x i => ∃ z, M.atPair d x z ∧ M.atPair R z i) at l
  refine ⟨L,?_⟩
  intro U u x hx e
  have hi := M.laws.K_spec.1.1.1.1 _ (omega_lt_K M) _ M.laws.infinity.1.1
  obtain ⟨A,a,hA,s⟩ := g.proj _ hi U u _ (hd.2 _ hx).1 (by rw [ev _ hx _ hi]; exact e)
  obtain ⟨i,V,j,v,hv,sub,sec⟩ := b A a _ (hd.2 _ hx).1 hA
  obtain ⟨W,hW⟩ := M.cut H.carrier (push d (M.env V))
    (fun z => Visits M (z 1) (z 0) (z 2)) (by unfold Visits; sets16410)
  have z (y) : M.mem y W ↔ M.mem y H.carrier ∧ M.mem (M.app d y) V :=
    (hW y).trans (and_congr_right (fun hy => visits hd hy))
  have o : M.mem W t := by
    apply locally_open g.top.toGroupTopology
    intro y hy
    obtain ⟨h,yv⟩ := (z _).mp hy
    obtain ⟨D,q,m,n⟩ := co V v y h yv
    exact ⟨D,q,m,fun _ h' => (z _).mpr ⟨g.top.subsets _ q _ h',n _ h'⟩⟩
  refine ⟨i,W,j,o,(z _).mpr ⟨hx,hv⟩,?_,?_⟩
  · intro y hy
    obtain ⟨h,yv⟩ := (z _).mp hy
    have h' := s _ (sub _ yv)
    rw [ev _ h _ hi] at h'
    exact h'
  · intro y
    rw [z y]
    constructor
    · rintro ⟨h,yv⟩
      exact (l.2 _ _ h j).mpr ⟨_,(hd.2 _ h).2,(sec _).mp yv⟩
    · intro h
      obtain ⟨q,p,t⟩ := rat l h
      exact ⟨(rdom l h).1,by rw [map_at hd p]; exact (sec _).mpr t⟩

/-- The actual §16.4.11 product obligation, including exact weight and
the initial topology for arbitrary internal guests. -/
theorem powers (M : ZFCModel.{u}) (gch : M.GCH) : Powers M := by
  intro H t h w
  obtain ⟨P,p⟩ := pointwise H
  obtain ⟨T,B,S,g⟩ := grid p h w.1 gch
  exact ⟨P,T,g.sin,g.weight w,p.carrier,p.unit,p.mul,g.proj,
    fun _ _ _ hs hf => g.initial hs hf⟩

end IU16411.Top
