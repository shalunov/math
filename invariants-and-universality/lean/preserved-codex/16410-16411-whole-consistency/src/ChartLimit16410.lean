import ExtendPartial16410

/-! Compatible internal direct limits without external well-foundedness
or any cofinality restriction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 39000000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {k W F X Y Z A B d e h C : M.obj}
variable {U : SignedGroupChart M W}

structure DiagramChain (U : SignedGroupChart M W) (k F h C : M.obj) : Prop where
  nonempty : ∃ A d, M.atPair C A d
  valid : ∀ A d, M.atPair C A d → PartialDiagram U k F h A d
  linear : ∀ A d B e, M.atPair C A d → M.atPair C B e →
    ExtendsGraph M A d B e ∨ ExtendsGraph M B e A d

theorem PartialDiagram.domain (P : PartialDiagram U k F h A d) : ExactDomain U.group d := by
  obtain ⟨S⟩ := signed_chart_exists A
  have inc := (chart_inc S U P.sub).1
  intro z hz
  obtain ⟨_,_,a,b,q,eq⟩ := ((raw_chart_iff U S P.sub).mp P.chart).1 z hz
  exact ⟨_,_,inc _ a,inc _ b,q,eq⟩

theorem DiagramChain.unions (P : DiagramChain U k F h C) :
    ∃ D E, (∀ A, M.mem A D ↔ ∃ d, M.atPair C A d) ∧ (∀ d, M.mem d E ↔ ∃ A, M.atPair C A d) ∧
      ∀ A d, M.atPair C A d → ExtendsGraph M A d (M.sUnion D) (M.sUnion E) := by
  obtain ⟨D,L⟩ := M.cut (M.power W) (M.env C) (fun s => ∃ d, M.atPair (s 1) (s 0) d) (by sets16410)
  obtain ⟨V,cuts,_⟩ := cut_space U.group
  obtain ⟨E,R⟩ := M.cut V (M.env C) (fun s => ∃ A, M.atPair (s 1) A (s 0)) (by sets16410)
  have left (A) : M.mem A D ↔ ∃ d, M.atPair C A d := by
    rw [L]
    exact ⟨fun h => h.2,fun ⟨d,p⟩ => ⟨(M.laws.power_spec _ _).mpr (P.valid _ _ p).sub,d,p⟩⟩
  have right (d) : M.mem d E ↔ ∃ A, M.atPair C A d := by
    rw [R]
    exact ⟨fun h => h.2,fun ⟨A,p⟩ => ⟨(cuts _).mpr (P.valid _ _ p).domain,A,p⟩⟩
  refine ⟨D,E,left,right,?_⟩
  intro A d ad
  have self : Slice M A d d := by
    obtain ⟨S⟩ := signed_chart_exists A
    have t := ((raw_chart_iff U S (P.valid _ _ ad).sub).mp (P.valid _ _ ad).chart).1
    exact (slice_of_agree S S (fun _ m => m) t t (fun _ _ _ _ _ => Iff.rfl)).2
  refine ⟨fun z hz => (M.laws.union_spec _ _).mpr ⟨_,(left _).mpr ⟨_,ad⟩,hz⟩,?_⟩
  intro z
  constructor
  · exact fun hz => ⟨(M.laws.union_spec _ _).mpr ⟨_,(right _).mpr ⟨_,ad⟩,hz⟩,((self _).mp hz).2⟩
  rintro ⟨m,a⟩
  obtain ⟨e,u,v⟩ := (M.laws.union_spec _ _).mp m
  obtain ⟨B,b⟩ := (right e).mp u
  rcases P.linear _ _ _ _ ad b with p|p
  · exact (p.2 _).mpr ⟨v,a⟩
  exact ((p.2 _).mp v).1

theorem local_metric (V : SignedGroupChart M Y)
    (d : M.obj)
    (localData : ∀ x y z, M.mem x V.group.carrier → M.mem y V.group.carrier → M.mem z V.group.carrier →
      ∃ A, ∃ S : SignedGroupChart M A, M.sub A Y ∧ M.mem x S.group.carrier ∧ M.mem y S.group.carrier ∧
        M.mem z S.group.carrier ∧ MetricCuts S.group d) : MetricCuts V.group d := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨_,_,_,a,b,_,m⟩ := localData _ _ _ hx hy hy
    exact m.finite _ _ a b
  · intro x y hx hy
    obtain ⟨_,_,_,a,b,_,m⟩ := localData _ _ _ hx hy hy
    exact m.upper _ _ a b
  · intro x y hx hy
    obtain ⟨_,_,_,a,b,_,m⟩ := localData _ _ _ hx hy hy
    exact m.rounded _ _ a b
  · intro x hx
    obtain ⟨_,_,_,a,_,_,m⟩ := localData _ _ _ hx hx hx
    exact m.diag _ a
  · intro x y hx hy
    obtain ⟨_,_,_,a,b,_,m⟩ := localData _ _ _ hx hy hy
    exact m.symm _ _ a b
  · intro x y z hx hy hz
    obtain ⟨_,_,_,a,b,c,m⟩ := localData _ _ _ hx hy hz
    exact m.triangle _ _ _ a b c
  · intro x y z hx hy hz q
    obtain ⟨_,S,r,a,b,c,m⟩ := localData _ _ _ hx hy hz
    have h := (chart_inc S V r).2
    rw [← h _ _ a b,← h _ _ a c]
    exact m.left _ _ _ a b c q
  intro x y z hx hy hz q
  obtain ⟨_,S,r,a,b,c,m⟩ := localData _ _ _ hx hy hz
  have h := (chart_inc S V r).2
  rw [← h _ _ b a,← h _ _ c a]
  exact m.right _ _ _ a b c q

theorem DiagramChain.limit (P : DiagramChain U k F h C) :
    ∃ Y e, PartialDiagram U k F h Y e ∧ ∀ A d, M.atPair C A d → ExtendsGraph M A d Y e := by
  obtain ⟨D,E,left,right,ext⟩ := P.unions
  obtain ⟨a,_,p⟩ := P.nonempty
  have ne := (left a).mpr ⟨_,p⟩
  have dir (A B) (ha : M.mem A D) (hb : M.mem B D) : ∃ R, M.mem R D ∧ M.sub A R ∧ M.sub B R := by
    obtain ⟨_,a⟩ := (left A).mp ha
    obtain ⟨_,b⟩ := (left B).mp hb
    rcases P.linear _ _ _ _ a b with l|r
    · exact ⟨B,hb,l.1,fun _ h => h⟩
    exact ⟨A,ha,fun _ h => h,r.1⟩
  have sub : M.sub (M.sUnion D) W := by
    intro x hx
    obtain ⟨_,m,b⟩ := (M.laws.union_spec _ _).mp hx
    obtain ⟨_,t⟩ := (left _).mp m
    exact (P.valid _ _ t).sub _ b
  obtain ⟨V⟩ := signed_chart_exists (M.sUnion D)
  have inc := (chart_inc V U sub).1
  have cover (x) (hx : M.mem x U.group.carrier) (ax : Over M (M.sUnion D) x) :=
    directed_support U hx ⟨a,ne⟩ dir ax
  have typed : ExactDomain V.group (M.sUnion E) := by
    intro z hz
    obtain ⟨d,m,b⟩ := (M.laws.union_spec _ _).mp hz
    obtain ⟨A,t⟩ := (right _).mp m
    obtain ⟨S⟩ := signed_chart_exists A
    have incl := (chart_inc S V (ext _ _ t).1).1
    have good := P.valid _ _ t
    obtain ⟨_,_,x,y,q,r⟩ := ((raw_chart_iff U S good.sub).mp good.chart).1 z b
    exact ⟨_,_,incl _ x,incl _ y,q,r⟩
  have compat {A d x y} (t : M.atPair C A d) (ax : Over M A x) (ay : Over M A y)
      (q : Radius M) : q.small (M.sUnion E) x y ↔ q.small d x y :=
    ((ext _ _ t).2 _ |>.trans (and_iff_left (test_over_iff.mpr ⟨ax,ay⟩))).symm
  refine ⟨M.sUnion D,M.sUnion E,⟨sub,?_,(raw_chart_iff U V sub).mpr ⟨typed,local_metric V _ ?_⟩,?_⟩,ext⟩
  · intro d f hd B i j hi ji hit
    obtain ⟨A,m,v⟩ := (M.laws.union_spec _ _).mp hit
    obtain ⟨_,t⟩ := (left _).mp m
    exact (M.laws.union_spec _ _).mpr ⟨A,m,(P.valid _ _ t).closed _ _ hd B _ _ hi ji v⟩
  · intro x y z hx hy hz
    have grow (w) (hw : M.mem w V.group.carrier) :=
      cover _ (inc _ hw) ((over_iff U V sub (inc _ hw)).mpr hw)
    obtain ⟨_,l,xl⟩ := grow _ hx
    obtain ⟨_,r,yr⟩ := grow _ hy
    obtain ⟨_,s,zs⟩ := grow _ hz
    obtain ⟨_,m,lm,rm⟩ := dir _ _ l r
    obtain ⟨A,b,mb,sb⟩ := dir _ _ m s
    obtain ⟨d,t⟩ := (left _).mp b
    obtain ⟨S⟩ := signed_chart_exists A
    have g := P.valid _ _ t
    have on (w) (hw : M.mem w U.group.carrier) := over_iff U S g.sub hw
    have su := (chart_inc S U g.sub).1
    refine ⟨A,S,(ext _ _ t).1,
      (on _ (inc _ hx)).mp (support_mono mb (support_mono lm xl)),
      (on _ (inc _ hy)).mp (support_mono mb (support_mono rm yr)),
      (on _ (inc _ hz)).mp (support_mono sb zs),?_⟩
    exact metric_cuts_congr ((raw_chart_iff U S g.sub).mp g.chart).2
      (fun _ _ u v => compat t ((on _ (su _ u)).mpr u) ((on _ (su _ v)).mpr v))
  intro e f X he b u x y hx hy ox oy ax ay q
  obtain ⟨_,l,xl⟩ := cover _ hx ox
  obtain ⟨_,r,yr⟩ := cover _ hy oy
  obtain ⟨A,m,lm,rm⟩ := dir _ _ l r
  obtain ⟨_,t⟩ := (left A).mp m
  have i := support_mono lm xl
  have j := support_mono rm yr
  exact (compat t i j q).trans ((P.valid _ _ t).matchOn _ _ _ he b u _ _ hx hy i j ax ay q)
end IU16410.DouchaMixed
