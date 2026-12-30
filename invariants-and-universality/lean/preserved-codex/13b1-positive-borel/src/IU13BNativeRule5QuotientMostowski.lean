import IU13BNativeRule5QuotientValues

/- Isolated internal Mostowski recursion from RelayInternalCollapseRecursionNative
and RelayInternalMostowskiNative. LevyGraph is the literal definition from
RelayLevyForcingNative. The internal well-foundedness predicate comes from
RelayLimitDescendingWitnessNative. No forcing, extender or collapse oracle. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 8000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B1.RankClock.Rule5.Mostowski
variable {V : ZFCModel.{0}}
section
variable {δ p n : V.obj}
def LevyGraph (V : ZFCModel.{0}) (p n δ : V.obj) : Prop :=
  (∀ t, V.mem t p → ∃ i j, V.mem i n ∧ V.mem j δ ∧ t = V.ordered i j) ∧
  ∀ i, V.mem i n → ∃ j, V.mem j δ ∧ V.atPair p i j ∧
    ∀ k, V.atPair p i k → k = j

theorem LevyGraph.map (h : LevyGraph V p n δ) : V.Map p n δ :=
  (Rel.map (P := V.atPair p) ⟨h.1,fun _ _ _ _ => Iff.rfl⟩ (fun i hi => by
    obtain ⟨j,hj,z,u⟩ := h.2 _ hi
    exact ⟨j,hj,z,fun z _ hz => u z hz⟩)).1

theorem LevyGraph.of_map (h : V.Map p n δ) : LevyGraph V p n δ := by
  constructor
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := h.1 _ ht
    exact ⟨_,_,hi,(h.2 _ hi).1,rfl⟩
  · intro i hi
    exact ⟨_,(h.2 _ hi).1,(h.2 _ hi).2,fun k r => (map_at h r).symm⟩

end
def InternallyWellFounded (V : ZFCModel.{0}) (U μ : V.obj) :=
  ∀ B, V.sub B U → (∃ x, V.mem x B) →
    ∃ x, V.mem x B ∧ ∀ y, V.mem y B → ¬ V.atPair μ y x


def CollapseCode (V : ZFCModel.{0}) (U μ D W G : V.obj) :=
  V.sub D U ∧ LevyGraph V G D W ∧
  (∀ x y, V.mem x D → V.mem y U → V.atPair μ y x → V.mem y D) ∧
  ∀ x a, V.atPair G x a → ∀ b, V.mem b a ↔
    ∃ y, V.mem y D ∧ V.atPair μ y x ∧ V.atPair G y b

def CollapseValue (V : ZFCModel.{0}) (U μ x a : V.obj) :=
  ∃ D W G, CollapseCode V U μ D W G ∧ V.atPair G x a

theorem collapse_value_unique {U μ x a b : V.obj} (wf : InternallyWellFounded V U μ)
    (l : CollapseValue V U μ x a) (r : CollapseValue V U μ x b) : a = b := by
  obtain ⟨D,W,G,cl,gg⟩ := l
  obtain ⟨E,Z,J,cr,jj⟩ := r
  obtain ⟨S,s⟩ := V.cut U (push G (V.env J))
    (fun q => ∃ a b, V.atPair (q 1) (q 0) a ∧ V.atPair (q 2) (q 0) b ∧ a ≠ b) (by sets16410)
  change ∀ x, V.mem x S ↔ V.mem x U ∧
    ∃ a b, V.atPair G x a ∧ V.atPair J x b ∧ a ≠ b at s
  apply Classical.byContradiction
  intro ne
  have xU := cl.1 _ (pair_domain cl.2.1.map gg).1
  obtain ⟨z,zz,min⟩ := wf S (fun x h => ((s _).mp h).1) ⟨_,(s _).mpr ⟨xU,_,_,gg,jj,ne⟩⟩
  obtain ⟨_,c,d,gz,jz,cd⟩ := (s _).mp zz
  have zD := (pair_domain cl.2.1.map gz).1
  have zE := (pair_domain cr.2.1.map jz).1
  apply cd
  apply V.laws.ext
  intro w
  constructor
  · intro wc
    obtain ⟨y,yD,yz,gy⟩ := (cl.2.2.2 _ _ gz _).mp wc
    have yU := cl.1 _ yD
    have yE := cr.2.2.1 _ _ zE yU yz
    have jy := (cr.2.1.map.2 _ yE).2
    have e : w = V.app J y := by
      apply Classical.byContradiction
      intro n
      exact min _ ((s _).mpr ⟨yU,_,_,gy,jy,n⟩) yz
    exact (cr.2.2.2 _ _ jz _).mpr ⟨y,yE,yz,e.symm ▸ jy⟩
  · intro wd
    obtain ⟨y,yE,yz,jy⟩ := (cr.2.2.2 _ _ jz _).mp wd
    have yU := cr.1 _ yE
    have yD := cl.2.2.1 _ _ zD yU yz
    have gy := (cl.2.1.map.2 _ yD).2
    have e : V.app G y = w := by
      apply Classical.byContradiction
      intro n
      exact min _ ((s _).mpr ⟨yU,_,_,gy,jy,n⟩) yz
    exact (cl.2.2.2 _ _ gz _).mpr ⟨y,yD,yz,e ▸ gy⟩

theorem collapse_value_downward {U μ x a y : V.obj} (l : CollapseValue V U μ x a)
    (yu : V.mem y U) (yx : V.atPair μ y x) : ∃ b, CollapseValue V U μ y b := by
  obtain ⟨D,W,G,cl,gg⟩ := l
  have yd := cl.2.2.1 _ _ (pair_domain cl.2.1.map gg).1 yu yx
  exact ⟨_,D,W,G,cl,(cl.2.1.map.2 _ yd).2⟩

theorem collapse_value_equation {U μ x a : V.obj} (wf : InternallyWellFounded V U μ)
    (l : CollapseValue V U μ x a) :
    ∀ b, V.mem b a ↔ ∃ y, V.mem y U ∧ V.atPair μ y x ∧ CollapseValue V U μ y b := by
  obtain ⟨D,W,G,cl,gg⟩ := l
  intro b
  constructor
  · intro r
    obtain ⟨y,yd,yx,gy⟩ := (cl.2.2.2 _ _ gg _).mp r
    exact ⟨y,cl.1 _ yd,yx,D,W,G,cl,gy⟩
  · rintro ⟨y,yu,yx,by'⟩
    have yd := cl.2.2.1 _ _ (pair_domain cl.2.1.map gg).1 yu yx
    have gy := (cl.2.1.map.2 _ yd).2
    have e := collapse_value_unique wf by' ⟨D,W,G,cl,gy⟩
    exact (cl.2.2.2 _ _ gg _).mpr ⟨y,yd,yx,e.symm ▸ gy⟩

/-- The exact local recursive graphs are first-order statements of the
original model. The cut and Replacement can thus collect their unique
true values without invoking external well-founded recursion. -/
theorem collapse_values_global {U μ : V.obj} (wf : InternallyWellFounded V U μ) :
    ∃ K T G, (∀ x, V.mem x K ↔ ∃ a, CollapseValue V U μ x a) ∧
      (∀ a, V.mem a T ↔ ∃ x, V.mem x K ∧ CollapseValue V U μ x a) ∧
      CollapseCode V U μ K T G ∧
      ∀ x a, V.mem x K → V.mem a T →
        (V.atPair G x a ↔ CollapseValue V U μ x a) := by
  obtain ⟨K,k⟩ := V.cut U (push U (V.env μ))
    (fun s => ∃ a, CollapseValue V (s 1) (s 2) (s 0) a)
    (by unfold CollapseValue CollapseCode LevyGraph; sets16410)
  change ∀ x, V.mem x K ↔ V.mem x U ∧ ∃ a, CollapseValue V U μ x a at k
  have kin x : V.mem x K ↔ ∃ a, CollapseValue V U μ x a := by
    refine (k _).trans ⟨And.right,?_⟩
    rintro ⟨a,D,W,G,c,g⟩
    exact ⟨c.1 _ (pair_domain c.2.1.map g).1, a,D,W,G,c,g⟩
  have form : V.D (fun s => CollapseValue V (s 2) (s 3) (s 1) (s 0)) := by
    unfold CollapseValue CollapseCode LevyGraph
    sets16410
  obtain ⟨φ,sem⟩ := form
  let p := push U (V.env μ)
  have read x a : φ.holds V.mem (push a (push x p)) ↔ CollapseValue V U μ x a := sem _
  obtain ⟨T,t⟩ := V.laws.replacement φ p K (by
    intro x xk
    obtain ⟨a,r⟩ := (kin _).mp xk
    exact ⟨a,(read _ _).mpr r,fun b br => collapse_value_unique wf ((read _ _).mp br) r⟩)
  have t' a : V.mem a T ↔ ∃ x, V.mem x K ∧ CollapseValue V U μ x a := by
    exact (t _).trans (exists_congr fun x => and_congr_right fun _ => read x a)
  obtain ⟨G,g⟩ := V.relate K T (push U (V.env μ))
    (fun s => CollapseValue V (s 2) (s 3) (s 0) (s 1))
    (by unfold CollapseValue CollapseCode LevyGraph; sets16410)
  change V.Rel K T G (CollapseValue V U μ) at g
  obtain ⟨gm,gv⟩ := g.map (by
    intro x xk
    obtain ⟨a,r⟩ := (kin _).mp xk
    exact ⟨a,(t' _).mpr ⟨x,xk,r⟩,r,fun _ _ b => collapse_value_unique wf b r⟩)
  have down x y (xk : V.mem x K) (yu : V.mem y U) (yx : V.atPair μ y x) :
      V.mem y K := (kin _).mpr (collapse_value_downward (gv _ xk) yu yx)
  refine ⟨K,T,G,kin,t',⟨fun x xk => ((k _).mp xk).1,LevyGraph.of_map gm,down,?_⟩,g.2⟩
  intro x a ga b
  obtain ⟨xk,at'⟩ := pair_domain gm ga
  have va := (g.2 _ _ xk at').mp ga
  refine (collapse_value_equation wf va _).trans ⟨?_,?_⟩
  · rintro ⟨y,yu,yx,vb⟩
    have yk := (kin _).mpr ⟨b,vb⟩
    exact ⟨y,yk,yx,(g.2 _ _ yk ((t' _).mpr ⟨y,yk,vb⟩)).mpr vb⟩
  · rintro ⟨y,yk,yx,gb⟩
    exact ⟨y,((k _).mp yk).1,yx,(g.2 _ _ yk (pair_domain gm gb).2).mp gb⟩


private def addOne (V : ZFCModel.{0}) (A a : V.obj) := V.sUnion (V.pair A (V.singleton a))

private theorem addOne_mem {A a x : V.obj} :
    V.mem x (addOne V A a) ↔ V.mem x A ∨ x = a := by
  change V.mem x (V.sUnion (V.pair A (V.pair a a))) ↔ _
  rw [V.laws.union_spec]
  constructor
  · rintro ⟨B,b,q⟩
    rcases (V.laws.pair_spec _ _ _).mp b with rfl|rfl
    · exact .inl q
    · exact .inr (((V.laws.pair_spec _ _ _).mp q).elim id id)
  · rintro (q|rfl)
    · exact ⟨A,(V.laws.pair_spec _ _ _).mpr (.inl rfl),q⟩
    · exact ⟨V.pair x x,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
        (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

private theorem collapse_extend_one {U μ K T G x a : V.obj}
    (g : CollapseCode V U μ K T G) (xu : V.mem x U) (xk : ¬ V.mem x K)
    (pred : ∀ y, V.mem y U → V.atPair μ y x → V.mem y K)
    (read : ∀ b, V.mem b a ↔ ∃ y, V.mem y K ∧ V.atPair μ y x ∧ V.atPair G y b) :
    CollapseValue V U μ x a := by
  let L := addOne V K x
  let W := addOne V T a
  let J := addOne V G (V.ordered x a)
  have atJ (y b : V.obj) : V.atPair J y b ↔ V.atPair G y b ∨ (y = x ∧ b = a) :=
    addOne_mem.trans (or_congr_right ⟨ordered_inj,fun ⟨rfl,rfl⟩ => rfl⟩)
  have atJold {y b : V.obj} (yk : V.mem y K) : V.atPair J y b ↔ V.atPair G y b :=
    (atJ _ _).trans ⟨fun h => h.elim id (fun p => (xk (p.1 ▸ yk)).elim),Or.inl⟩
  have oldX (b : V.obj) : ¬ V.atPair G x b :=
    fun h => xk (pair_domain g.2.1.map h).1
  have atJx (b : V.obj) : V.atPair J x b ↔ b = a :=
    (atJ _ _).trans ⟨fun r => r.elim (fun q => (oldX _ q).elim) And.right,fun q => .inr ⟨rfl,q⟩⟩
  have sub : V.sub L U := fun y yy =>
    (addOne_mem.mp yy).elim (g.1 _) (fun r => r.symm ▸ xu)
  have down y z (yl : V.mem y L) (zu : V.mem z U) (zy : V.atPair μ z y) :
      V.mem z K := by
    rcases addOne_mem.mp yl with yk|rfl
    · exact g.2.2.1 _ _ yk zu zy
    · exact pred _ zu zy
  have gm := g.2.1.map
  have lg : LevyGraph V J L W := by
    refine ⟨?_,?_⟩
    · intro r rj
      rcases addOne_mem.mp rj with rg|rfl
      · obtain ⟨y,b,yk,bt,rfl⟩ := g.2.1.1 _ rg
        exact ⟨y,b,addOne_mem.mpr (.inl yk),addOne_mem.mpr (.inl bt),rfl⟩
      · exact ⟨x,a,addOne_mem.mpr (.inr rfl),addOne_mem.mpr (.inr rfl),rfl⟩
    · intro y yl
      rcases addOne_mem.mp yl with yk|rfl
      · obtain ⟨b,bt,gb,unique⟩ := g.2.1.2 _ yk
        exact ⟨b,addOne_mem.mpr (.inl bt),(atJold yk).mpr gb,fun k p => unique _ ((atJold yk).mp p)⟩
      · exact ⟨a,addOne_mem.mpr (.inr rfl),(atJx _).mpr rfl,fun k p => (atJx _).mp p⟩
  refine ⟨L,W,J,⟨sub,lg,fun y z yl zu zy => addOne_mem.mpr (.inl (down _ _ yl zu zy)),?_⟩,
    (atJx _).mpr rfl⟩
  intro y b jb c
  have yl := (pair_domain lg.map jb).1
  rcases addOne_mem.mp yl with yk|rfl
  · refine (g.2.2.2 _ _ ((atJold yk).mp jb) _).trans ⟨?_,?_⟩
    · rintro ⟨z,zk,zy,zc⟩
      exact ⟨z,addOne_mem.mpr (.inl zk),zy,(atJold zk).mpr zc⟩
    · rintro ⟨z,zl,zy,zc⟩
      have zk := down _ _ yl (sub _ zl) zy
      exact ⟨z,zk,zy,(atJold zk).mp zc⟩
  · have r := (atJx _).mp jb
    subst b
    refine (read c).trans ⟨?_,?_⟩
    · rintro ⟨z,zk,zx,zc⟩
      exact ⟨z,addOne_mem.mpr (.inl zk),zx,(atJold zk).mpr zc⟩
    · rintro ⟨z,zl,zx,zc⟩
      have zk := down _ _ yl (sub _ zl) zx
      exact ⟨z,zk,zx,(atJold zk).mp zc⟩

theorem actual_internal_collapse_total {U μ : V.obj} (wf : InternallyWellFounded V U μ) :
    ∃ T G, CollapseCode V U μ U T G ∧ V.Onto G U T := by
  obtain ⟨K,T,G,k,t,g,read⟩ := collapse_values_global wf
  have all : ∀ x, V.mem x U → V.mem x K := by
    intro x xu
    apply Classical.byContradiction
    intro xk
    obtain ⟨N,n⟩ := V.cut U (V.env K) (fun s => ¬ V.mem (s 0) (s 1)) (by sets16410)
    change ∀ x, V.mem x N ↔ V.mem x U ∧ ¬ V.mem x K at n
    obtain ⟨y,yn,ymin⟩ := wf N (fun a an => ((n _).mp an).1) ⟨_,(n _).mpr ⟨xu,xk⟩⟩
    obtain ⟨yu,yk⟩ := (n _).mp yn
    have pred z (zu : V.mem z U) (zy : V.atPair μ z y) : V.mem z K := by
      apply Classical.byContradiction
      intro no
      exact ymin _ ((n _).mpr ⟨zu,no⟩) zy
    obtain ⟨a,aa⟩ := V.cut (V.sUnion (V.power T)) (push K (push μ (push G (V.env y))))
      (fun s => ∃ z, V.mem z (s 1) ∧ V.atPair (s 2) z (s 4) ∧ V.atPair (s 3) z (s 0)) (by sets16410)
    change ∀ b, V.mem b a ↔ V.mem b (V.sUnion (V.power T)) ∧
      ∃ z, V.mem z K ∧ V.atPair μ z y ∧ V.atPair G z b at aa
    have ar b : V.mem b a ↔ ∃ z, V.mem z K ∧ V.atPair μ z y ∧ V.atPair G z b := by
      refine (aa _).trans ⟨And.right,?_⟩
      rintro ⟨z,zk,zy,gb⟩
      have bt := (pair_domain g.2.1.map gb).2
      have tp : V.mem T (V.power T) := (V.laws.power_spec _ _).mpr (fun _ a => a)
      exact ⟨(V.laws.union_spec _ _).mpr ⟨T,tp,bt⟩,z,zk,zy,gb⟩
    exact yk ((k _).mpr ⟨_,collapse_extend_one g yu yk pred ar⟩)
  have same : K = U := V.laws.ext _ _ (fun x => ⟨g.1 _,all _⟩)
  subst K
  refine ⟨T,G,g,?_⟩
  intro a at'
  obtain ⟨x,xu,xa⟩ := (t _).mp at'
  exact ⟨x,xu,map_at g.2.1.map ((read _ _ xu at').mpr xa)⟩

theorem actual_internal_mostowski {U μ : V.obj} (wf : InternallyWellFounded V U μ)
    (sep : ∀ x y, V.mem x U → V.mem y U → x ≠ y →
      ∃ z, V.mem z U ∧
        ((V.atPair μ z x ∧ ¬ V.atPair μ z y) ∨ (V.atPair μ z y ∧ ¬ V.atPair μ z x))) :
    ∃ T G, V.Map G U T ∧ V.Onto G U T ∧ V.InjOn G U ∧ V.isTrans T ∧
      ∀ x y, V.mem x U → V.mem y U →
        (V.mem (V.app G x) (V.app G y) ↔ V.atPair μ x y) := by
  obtain ⟨T,G,g,onto⟩ := actual_internal_collapse_total wf
  have gm := g.2.1.map
  have inj : V.InjOn G U := by
    intro x y xu yu eq
    apply Classical.byContradiction
    intro ne
    obtain ⟨D,d⟩ := V.cut U (V.env G)
      (fun s => ∃ y a, V.atPair (s 1) (s 0) a ∧ V.atPair (s 1) y a ∧ y ≠ s 0) (by sets16410)
    change ∀ x, V.mem x D ↔ V.mem x U ∧
      ∃ y a, V.atPair G x a ∧ V.atPair G y a ∧ y ≠ x at d
    have xbad := (d _).mpr ⟨xu,y,_,(gm.2 _ xu).2,eq.symm ▸ (gm.2 _ yu).2,Ne.symm ne⟩
    obtain ⟨x,xd,least⟩ := wf D (fun z zd => ((d _).mp zd).1) ⟨_,xbad⟩
    obtain ⟨xu,y,a,gx,gy,yx⟩ := (d _).mp xd
    have yu := (pair_domain gm gy).1
    have aligned z w b (zu : V.mem z U) (zx : V.atPair μ z x)
        (gz : V.atPair G z b) (gw : V.atPair G w b) : z = w := by
      apply Classical.byContradiction
      intro ne
      exact least _ ((d _).mpr ⟨zu,w,_,gz,gw,Ne.symm ne⟩) zx
    obtain ⟨z,zu,s⟩ := sep _ _ xu yu (Ne.symm yx)
    rcases s with ⟨zx,zy⟩|⟨zy,zx⟩
    · have gz := (gm.2 _ zu).2
      have mema := (g.2.2.2 _ _ gx _).mpr ⟨z,zu,zx,gz⟩
      obtain ⟨w,_,wy,gw⟩ := (g.2.2.2 _ _ gy _).mp mema
      exact zy ((aligned _ _ _ zu zx gz gw).symm ▸ wy)
    · have gz := (gm.2 _ zu).2
      have mema := (g.2.2.2 _ _ gy _).mpr ⟨z,zu,zy,gz⟩
      obtain ⟨w,wu,wx,gw⟩ := (g.2.2.2 _ _ gx _).mp mema
      exact zx ((aligned _ _ _ wu wx gw gz) ▸ wx)
  refine ⟨T,G,gm,onto,inj,?_,?_⟩
  · intro x xt a ax
    obtain ⟨y,yu,rfl⟩ := onto _ xt
    obtain ⟨z,zu,_,gz⟩ := (g.2.2.2 _ _ (gm.2 _ yu).2 _).mp ax
    exact (map_at gm gz) ▸ (gm.2 _ zu).1
  · intro x y xu yu
    refine (g.2.2.2 _ _ (gm.2 _ yu).2 _).trans ⟨?_,?_⟩
    · rintro ⟨z,zu,zy,r⟩
      exact inj _ _ zu xu (map_at gm r) ▸ zy
    · intro xy
      exact ⟨x,xu,xy,(gm.2 _ xu).2⟩

end IU13B1.RankClock.Rule5.Mostowski
