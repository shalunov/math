import RelayInternalCollapseRecursionNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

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
    by_contra xk
    obtain ⟨N,n⟩ := V.cut U (V.env K) (fun s => ¬ V.mem (s 0) (s 1)) (by sets16410)
    change ∀ x, V.mem x N ↔ V.mem x U ∧ ¬ V.mem x K at n
    obtain ⟨y,yn,ymin⟩ := wf N (fun a an => ((n _).mp an).1) ⟨_,(n _).mpr ⟨xu,xk⟩⟩
    obtain ⟨yu,yk⟩ := (n _).mp yn
    have pred z (zu : V.mem z U) (zy : V.atPair μ z y) : V.mem z K := by
      by_contra! no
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
    by_contra ne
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
      by_contra ne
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

end IU13B2.Dyadic.InternalTree.Loom
