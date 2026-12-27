import IU11122GenericGrid
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

variable {T H U m W : V.obj}

def SimpleMeas (V : ZFCModel.{0}) (j x b u T m : V.obj) :=
  ∃ L B, FiniteSet V B ∧ Meas V.toSets x b B (V.power B) L ∧
    (∀ F, V.mem F x → ∃ a, Round V F u T m a ∧ V.app L F = V.ordered a m ∧
      Ratio V.toSets (V.app L F) a m) ∧
    ∀ t, ∃ e, Pre V.toSets x L t e ∧ Local V j x e ∧ Controls V x e u

theorem simple_meas (alg : Algebra V j x b) (fin : FiniteSubset V.toSets u j)
    (T : V.obj) (mm : V.mem m V.omega) (mp : V.mem V.empty m) :
    SimpleMeas V j x b u T m := by
  obtain ⟨L,B,mL,fb,rule,dep⟩ := simple x u T mm mp
  have pulls (t) : ∃ e, Pre V.toSets x L t e ∧ Local V j x e ∧ Controls V x e u := by
    obtain ⟨e,he⟩ := V.cut x (push L (V.env t))
      (fun z => ∃ w, V.atPair (z 1) (z 0) w ∧ V.mem w (z 2)) (by int16410)
    have pe : Pre V.toSets x L t e := (pull_iff mL).mp he
    have co : Controls V x e u := by
      intro F Z hf hz agree
      rw [pe F,pe Z,and_iff_right hf,and_iff_right hz,dep F Z hf hz agree]
    exact ⟨e,pe,⟨fun z h => ((pe z).mp h).1,u,fin,co⟩,co⟩
  refine ⟨L,B,fb,⟨mL,?_⟩,rule,pulls⟩
  intro a _
  obtain ⟨e,pe,loc,_⟩ := pulls a
  exact ⟨e,local_event alg loc,pe⟩

theorem ground_hit (ay : Algebra V s y c) (us : V.sub u s)
    (mt : V.Map T m c) (te : V.atPair T i e) (co : Controls V y e u)
    (zy : V.mem z y) : Hit V z u T i ↔ V.mem z e := by
  have mz := (ay.1 _).mp zy
  constructor
  · rintro ⟨a,w,ta,wa,ok⟩
    have eq := (map_at mt ta).symm.trans (map_at mt te)
    subst a
    have wy := (V.laws.power_spec _ _).mp (ay.2.1.1 _ (pair_domain mt te).2) _ wa
    have mw := (ay.1 _).mp wy
    refine (co w z wy zy ?_).mp wa
    intro k v hk
    obtain ⟨a,za,wa⟩ := ok k hk
    exact ⟨fun h => ((map_at mw wa).symm.trans (map_at mw h)) ▸ za,
      fun h => ((map_at mz za).symm.trans (map_at mz h)) ▸ wa⟩
  · intro ze
    exact ⟨e,z,te,ze,fun k hk => ⟨_,(mz.2 _ (us k hk)).2,(mz.2 _ (us k hk)).2⟩⟩

theorem eval_unique {F W' : V.obj} (dy : Dyadic V d)
    (e : Eval V F d U H W) (e' : Eval V F d U H W') : W = W' := by
  obtain ⟨_,mw⟩ := e.1
  obtain ⟨_,mw'⟩ := e'.1
  have eq (i) (hi : V.mem i V.omega) : V.app W i = V.app W' i := by
    obtain ⟨a,ra,wa,_⟩ := e.2 i hi
    obtain ⟨b,rb,wb,_⟩ := e'.2 i hi
    rw [wa,wb,round_unique (dy.map.2 _ hi).1 ra rb]
  apply V.laws.ext
  intro z
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mw.1 z h
    rw [eq i hi]
    exact (mw'.2 _ hi).2
  · intro h
    obtain ⟨i,hi,rfl⟩ := mw'.1 z h
    rw [← eq i hi]
    exact (mw.2 _ hi).2

/-- Pointwise correctness outside the actual factor limsup. The assertion
is uniform over normalized cuts with these threshold answers. -/
theorem factor_grid (ay : Algebra V s y c) (mq : V.Map q V.omega o)
    (mh : V.Map h V.omega c) (tab : Tables V s y c ν q h d f U H)
    (zy : V.mem z y) (good : EventuallyOff V f z)
    (ev : Eval V z d U H W) (norm : Normalized V x)
    (read : ∀ i, V.mem i V.omega → (V.mem z (V.app h i) ↔ V.mem (V.app q i) x)) :
    GridRead V W x d := by
  obtain ⟨n,hn,off⟩ := good
  refine ⟨n,hn,?_⟩
  intro i hi ni
  let M := tab.dy.width ⟨i,hi⟩
  have mp : 0 < M := tab.dy.pos _
  have test (k : N V) (kp : 0 < k) (lt : k < M) :
      Hit V z (V.app U i) (V.app H i) k.val ↔ V.mem (frac k M) x := by
    obtain ⟨mt,tests⟩ := tab.row _ hi
    obtain ⟨e,te,co,zero|cell⟩ := tests k.val (N.lt.mp lt)
    · exact (N.pos.mp kp zero.1).elim
    obtain ⟨_,v,w,p,hv,eq,qv,hw,close⟩ := cell
    subst p
    have eqh := map_at mh hw
    subst w
    have h := (ground_hit ay (tab.finite _ hi).1 mt te co zy).trans
      ((close z (off i hi ni)).symm.trans (read v hv))
    rw [map_at mq qv] at h
    exact h
  have rg := round_grid norm mp test
  obtain ⟨a,ra,wa,_⟩ := ev.2 _ hi
  exact ⟨a,by rw [round_unique M.num ra rg]; exact idx_spec norm.1 mp,wa⟩

def GoodFactor (V : ZFCModel.{0}) (y q h d f U H : V.obj) :=
  ∀ z, V.mem z y → EventuallyOff V f z →
    ∃ W, Eval V z d U H W ∧ ∀ x, Normalized V x →
      (∀ i, V.mem i V.omega → (V.mem z (V.app h i) ↔ V.mem (V.app q i) x)) →
      GridRead V W x d ∧ CutLimit V W x

theorem good_factor (ay : Algebra V s y c) (mq : V.Map q V.omega o)
    (mh : V.Map h V.omega c) (tab : Tables V s y c ν q h d f U H) :
    GoodFactor V y q h d f U H := by
  intro z zy good
  obtain ⟨_,mH⟩ := tab.graphs
  obtain ⟨W,ev⟩ := eval_exists z tab.dy.map
    (fun i hi => N.lt.mp (tab.dy.pos ⟨i,hi⟩)) tab.supports mH
  refine ⟨W,ev,?_⟩
  intro x norm read
  have grid := factor_grid ay mq mh tab zy good ev norm read
  exact ⟨grid,grid_limit norm.1 tab.dy grid⟩

end
end IU11122
