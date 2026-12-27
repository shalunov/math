import IU11121Retraction
/-! Exact ground event factorization, with no null-set quotient. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
open IU11121.Extension (Controls Supported dSupported supports_sigma joint_support)

theorem recover (alg : Algebra V j x b) (_cut : Algebra V s y c) (sub : V.sub s j)
    (mf : V.Map f x y) (ef : Restricts V x s f) (mg : V.Map g y x) (eg : Fills V y j s g)
    (h : V.mem e b) (ctl : Controls V x e s) (pre : Pre V.toSets y g e a) :
    Pre V.toSets x f a e := by
  intro z
  have cap := (V.laws.power_spec x e).mp (alg.2.1.1 e h)
  have iff (hz : V.mem z x) : V.mem z e ↔ V.mem (V.app f z) a := by
    have fy := (mf.2 z hz).1
    have gx := (mg.2 _ fy).1
    have eq (i) (hi : V.mem i s) : V.app (V.app g (V.app f z)) i = V.app z i :=
      ((eg _ fy _ (sub i hi)).1 hi).trans (ef _ hz _ hi)
    have same := ctl z _ hz gx (by
      intro i w hi
      have mz := (alg.1 _).mp hz
      have mt := (alg.1 _).mp gx
      exact ⟨fun l => ((eq i hi).trans (map_at mz l)) ▸ (mt.2 _ (sub i hi)).2,
        fun l => ((eq i hi).symm.trans (map_at mt l)) ▸ (mz.2 _ (sub i hi)).2⟩)
    exact same.trans ((pre _).trans (and_iff_right fy)).symm
  exact ⟨fun he => ⟨cap _ he,(iff (cap _ he)).mp he⟩,fun he => (iff he.1).mpr he.2⟩

def Factor (V : ZFCModel.{0}) (j x b e : V.obj) : Prop :=
  ∃ s y c f a, V.sub s j ∧ V.AtMost s V.omega ∧ Algebra V s y c ∧
    Meas V.toSets x b y c f ∧ Restricts V x s f ∧ V.mem a c ∧ Pre V.toSets x f a e

theorem factor_iff (alg : Algebra V j x b) :
    Factor V j x b e ↔ V.mem e b ∧ Supported V j x V.omega e := by
  constructor
  · rintro ⟨s,y,c,f,a,sj,small,cut,m,read,ac,p⟩
    obtain ⟨u,hu,pr⟩ := m.2 _ ac
    have eq := V.laws.ext e u fun z => (p z).trans (pr z).symm
    refine ⟨eq.symm ▸ hu,s,sj,small,?_⟩
    intro r t hr ht same
    have q : V.app f r = V.app f t := by
      apply V.map_ext ((cut.1 _).mp (m.1.2 _ hr).1) ((cut.1 _).mp (m.1.2 _ ht).1)
      intro i hi
      have it : V.mem i j := sj _ hi
      exact (read r hr i hi).trans ((map_at ((alg.1 _).mp hr)
        ((same i _ hi).mpr (((alg.1 _).mp ht).2 i it).2)).trans (read t ht i hi).symm)
    rw [p,p,q,and_iff_right hr,and_iff_right ht]
  · rintro ⟨h,s,sub,sm,ctl⟩
    obtain ⟨y,c,cut⟩ := build V s
    obtain ⟨f,mf,hf⟩ := restriction alg cut sub
    obtain ⟨g,mg,hg⟩ := filler_meas alg cut sub
    obtain ⟨a,ac,p⟩ := mg.2 _ h
    exact ⟨s,y,c,f,a,sub,sm,cut,mf,hf,ac,recover alg cut sub mf.1 hf mg.1 hg h ctl p⟩

theorem factor_algebra (alg : Algebra V j x b) :
    ∃ B, Sigma V.toSets x B ∧ (∀ e, V.mem e B ↔ Factor V j x b e) ∧ B = b := by
  obtain ⟨B,h⟩ := V.cut b (push j (push x (V.env V.omega))) _ (dSupported V 1 2 3 0)
  have read (e) : V.mem e B ↔ V.mem e b ∧ Supported V j x V.omega e := h e
  have sig := supports_sigma (V := V) alg.2.1 read
  refine ⟨B,sig,fun e => (read e).trans (factor_iff alg).symm,?_⟩
  have sub : V.sub b B := by
    apply alg.2.2.2 B sig
    intro e he
    have eb := alg.2.2.1 _ he
    obtain ⟨s,t,⟨sj,n,hn,g,hg,gi,_⟩,_,ct⟩ := he
    refine (read e).mpr ⟨eb,s,sj,ZFCModel.trans (M := V) ⟨g,hg,gi⟩
      (sub_bound (V.omega_ord.1 _ hn)),?_⟩
    intro r y rx yx eq
    have same (i) (h : V.mem i s) : V.app r i = V.app y i :=
      map_at ((alg.1 _).mp rx) ((eq i _ h).mpr (((alg.1 _).mp yx).2 _ (sj i h)).2)
    rw [ct,ct]
    exact ⟨fun t => ⟨yx,fun i h => (same _ h).symm.trans (t.2 i h)⟩,
      fun t => ⟨rx,fun i h => (same _ h).trans (t.2 i h)⟩⟩
  exact V.laws.ext _ _ fun e => ⟨fun he => ((read _).mp he).1,sub e⟩

theorem factor_event (alg : Algebra V j x b) (h : V.mem e b) : Factor V j x b e := by
  obtain ⟨_,_,read,rfl⟩ := factor_algebra alg
  exact (read _).mp h

theorem common (alg : Algebra V j x b) (si : V.sub i V.omega) (m : V.Map p i b) :
    ∃ s y c f g q, V.sub s j ∧ V.AtMost s V.omega ∧ Algebra V s y c ∧
      Meas V.toSets x b y c f ∧ Restricts V x s f ∧
      Meas V.toSets y c x b g ∧ Fills V y j s g ∧
      (∀ z, V.mem z y → V.app f (V.app g z) = z) ∧ V.Map q i c ∧
      ∀ z, V.mem z i → Pre V.toSets x f (V.app q z) (V.app p z) ∧
        Pre V.toSets y g (V.app p z) (V.app q z) := by
  have small (z) (hz : V.mem z i) :=
    ((factor_iff alg).mp (factor_event alg (m.2 z hz).1)).2
  obtain ⟨s,sub,sm,ctl⟩ := joint_support (V := V) ⟨V.omega_card,.inl rfl⟩ si m small
  obtain ⟨y,c,cut⟩ := build V s
  obtain ⟨f,mf,hf⟩ := restriction alg cut sub
  obtain ⟨g,mg,hg⟩ := filler_meas alg cut sub
  obtain ⟨q,mq,hq⟩ := gather (V := V) (c := c) mg.1 m (fun z hz => mg.2 _ (m.2 _ hz).1)
  exact ⟨s,y,c,f,g,q,sub,sm,cut,mf,hf,mg,hg,
    fun _ => right_inverse cut sub mf.1 hf mg.1 hg,mq,fun z hz =>
      ⟨recover alg cut sub mf.1 hf mg.1 hg (m.2 _ hz).1 (ctl _ hz) (hq z hz),hq z hz⟩⟩

theorem sequence_readout (alg : Algebra V j x b) (m : V.Map p V.omega b) :
    ∃ s y c f q d e, V.sub s j ∧ V.AtMost s V.omega ∧ Algebra V s y c ∧
      Meas V.toSets x b y c f ∧ Restricts V x s f ∧ V.Map q V.omega c ∧
      (∀ n, V.mem n V.omega → Pre V.toSets x f (V.app q n) (V.app p n)) ∧
      V.mem d c ∧ UnionSeq V.toSets q d ∧ V.mem e b ∧ UnionSeq V.toSets p e ∧
      Pre V.toSets x f d e := by
  obtain ⟨s,y,c,f,_,q,sj,sm,cut,mf,hf,_,_,_,mq,hq⟩ := common alg (fun _ h => h) m
  obtain ⟨d,dc,u⟩ := union_event (V := V) cut.2.1 mq
  obtain ⟨e,eb,v⟩ := union_event (V := V) alg.2.1 m
  refine ⟨s,y,c,f,q,d,e,sj,sm,cut,mf,hf,mq,fun _ h => (hq _ h).1,dc,u,eb,v,?_⟩
  intro r
  rw [v,u]
  constructor
  · rintro ⟨n,hn,t⟩
    obtain ⟨rx,h⟩ := ((hq n hn).1 r).mp t
    exact ⟨rx,n,hn,h⟩
  · rintro ⟨rx,n,hn,t⟩
    exact ⟨n,hn,((hq n hn).1 r).mpr ⟨rx,t⟩⟩

end IU11121.ProductSpace
