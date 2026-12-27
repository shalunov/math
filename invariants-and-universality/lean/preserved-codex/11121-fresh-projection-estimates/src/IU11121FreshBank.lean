import IU11121FreshFilter
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive.Fresh

noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

variable {W : ZFCModel.{0}} {R : RandomOver V W k}
variable {W' : ZFCModel.{0}} {S' : RandomOver V W' l} {T' : W'.obj}

def OnProjection (V : ZFCModel.{0}) (x p d : V.obj) : Prop :=
  ∀ z y, V.mem z x → V.mem y x → V.app p z = V.app p y → (V.mem z d ↔ V.mem y d)

theorem bank (sq : ProdSet V.toSets J V.omega Y)
    (meas : Meas V.toSets R.space R.events S'.space S'.events p)
    (link : ∀ a t, V.mem a S'.events → Pre V.toSets R.space p a t →
      (W.mem (R.old t) R.G ↔ W'.mem (S'.old a) S'.G))
    (mq : V.Map q V.omega Y) (oq : V.Onto q V.omega Y) (mf : V.Map f V.omega S'.events)
    (ev : ∀ n, V.mem n V.omega →
      (W'.mem (S'.old (V.app q n)) T' ↔ W'.mem (S'.old (V.app f n)) S'.G)) :
    ∃ X U, V.Map U J X ∧ ∀ j, V.mem j J →
      V.Map (V.app U j) V.omega R.events ∧ ∀ i, V.mem i V.omega →
      OnProjection V R.space p (V.app (V.app U j) i) ∧
      (W.mem (R.old (V.app (V.app U j) i)) R.G ↔
        W'.mem (S'.old (V.ordered j i)) T') := by
  obtain ⟨a,ha⟩ := V.relate Y R.events (push q (push f (push R.space (V.env p))))
    (fun z => ∃ n d, V.atPair (z 2) n (z 0) ∧ V.atPair (z 3) n d ∧
      ∀ y, V.mem y (z 1) ↔ V.mem y (z 4) ∧ ∃ u, V.atPair (z 5) y u ∧ V.mem u d)
    (by sets16410)
  change V.Rel Y R.events a (fun s t => ∃ n d, V.atPair q n s ∧ V.atPair f n d ∧
    ∀ y, V.mem y t ↔ V.mem y R.space ∧ ∃ u, V.atPair p y u ∧ V.mem u d) at ha
  obtain ⟨g,mg,hg⟩ := select ha (by
    intro s hs
    obtain ⟨n,hn,rfl⟩ := oq s hs
    obtain ⟨t,ht,pre⟩ := meas.2 _ (mf.2 _ hn).1
    refine ⟨t,ht,n,_,(mq.2 _ hn).2,(mf.2 _ hn).2,fun y => (pre y).trans ?_⟩
    refine and_congr_right fun hy => ⟨fun m => ⟨_,(meas.1.2 _ hy).2,m⟩,?_⟩
    exact fun ⟨u,h,m⟩ => (map_at meas.1 h).symm ▸ m)
  have one (s) (hs : V.mem s Y) : OnProjection V R.space p (V.app g s) ∧
      (W.mem (R.old (V.app g s)) R.G ↔ W'.mem (S'.old s) T') := by
    obtain ⟨n,d,hq,hf,mem⟩ := hg s hs
    have hn := (pair_domain mq hq).1
    have pre : Pre V.toSets R.space p d (V.app g s) := by
      intro y
      rw [mem]
      exact and_congr_right fun hy => ⟨fun ⟨u,h,m⟩ => (map_at meas.1 h).symm ▸ m,
        fun m => ⟨_,(meas.1.2 _ hy).2,m⟩⟩
    refine ⟨fun z y hz hy eq => ?_,(link d _ (pair_domain mf hf).2 pre).trans ?_⟩
    · rw [pre,pre,and_iff_right hz,and_iff_right hy,eq]
    rw [← map_at mf hf,← map_at mq hq]
    exact (ev _ hn).symm
  obtain ⟨X,hX⟩ := V.map_space V.omega R.events
  obtain ⟨t,ht⟩ := V.relate J X (push V.omega (V.env g))
    (fun z => ∀ i, V.mem i (z 2) → ∃ s d, s = V.ordered (z 0) i ∧
      V.atPair (z 3) s d ∧ V.atPair (z 1) i d) (by sets16410)
  change V.Rel J X t (fun j u => ∀ i, V.mem i V.omega → ∃ s d, s = V.ordered j i ∧
    V.atPair g s d ∧ V.atPair u i d) at ht
  have on (j) (hj : V.mem j J) (i) (hi : V.mem i V.omega) :
      V.mem (V.ordered j i) Y := (sq _).mpr ⟨j,i,hj,hi,rfl⟩
  obtain ⟨U,mU,hU⟩ := select ht (by
    intro j hj
    obtain ⟨r,hr⟩ := V.relate V.omega R.events (push j (V.env g))
      (fun z => ∃ s, s = V.ordered (z 2) (z 0) ∧ V.atPair (z 3) s (z 1)) (by sets16410)
    obtain ⟨u,mu,hu⟩ := select hr (fun i hi =>
      ⟨_,(mg.2 _ (on j hj i hi)).1,_,rfl,(mg.2 _ (on j hj i hi)).2⟩)
    refine ⟨u,(hX _).mpr mu,fun i hi => ?_⟩
    obtain ⟨s,e,atg⟩ := hu i hi
    exact ⟨s,_,e,atg,(mu.2 _ hi).2⟩)
  refine ⟨X,U,mU,fun j hj => ?_⟩
  have mu := (hX _).mp (mU.2 _ hj).1
  refine ⟨mu,fun i hi => ?_⟩
  obtain ⟨s,d,rfl',ag,au⟩ := hU j hj i hi
  subst s
  rw [map_at mu au,← map_at mg ag]
  exact one _ (on j hj i hi)

end
end IU11121.Spectra.Recursive.Fresh
