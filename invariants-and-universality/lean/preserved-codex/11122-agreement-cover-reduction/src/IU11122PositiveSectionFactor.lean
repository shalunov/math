import IU11122OpenQueryTruth

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

theorem prepend_event (mf : V.Map f V.omega b) (hp : V.mem p b) :
    ∃ w, V.Map w V.omega b ∧ V.app w V.empty = p ∧
      ∀ n, V.mem n V.omega → V.app w (V.succ n) = V.app f n := by
  obtain ⟨r,rel⟩ := V.relate V.omega b (push p (push f (push V.omega (V.env V.empty))))
    (fun s => (s 0 = s 5 ∧ s 1 = s 2) ∨
      ∃ n, V.mem n (s 4) ∧ s 0 = V.succ n ∧ V.atPair (s 3) n (s 1)) (by sets16410)
  obtain ⟨w,mw,read⟩ := select rel (by
    intro i mi
    rcases V.pred _ mi with rfl|⟨n,mn,rfl⟩
    · exact ⟨_,hp,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,(mf.2 n mn).1,.inr ⟨n,mn,rfl,(mf.2 n mn).2⟩⟩)
  refine ⟨w,mw,?_,?_⟩
  · rcases read _ V.laws.infinity.1.1 with h|⟨n,_,e,_⟩
    · exact h.2
    exact (V.succ_ne _ e.symm).elim
  intro n mn
  obtain ⟨m,mm,e,h⟩ := (read _ (V.laws.infinity.1.2 _ mn)).resolve_left
    (fun h => V.succ_ne _ h.1)
  obtain rfl := V.succ_inj mn mm e
  exact (map_at mf h).symm

theorem shifted_roster (mf : V.Map f V.omega b) :
    ∃ g, V.Map g V.omega b ∧ ∀ n, V.mem n V.omega → V.app g n = V.app f (V.succ n) := by
  obtain ⟨r,rel⟩ := V.relate V.omega b (V.env f)
    (fun s => ∃ i, i = V.succ (s 0) ∧ V.atPair (s 2) i (s 1)) (by sets16410)
  obtain ⟨g,mg,read⟩ := select rel (by
    intro n mn
    have h := mf.2 _ (V.laws.infinity.1.2 _ mn)
    exact ⟨_,h.1,_,rfl,h.2⟩)
  refine ⟨g,mg,?_⟩
  intro n mn
  obtain ⟨i,rfl,h⟩ := read n mn
  exact (map_at mf h).symm

theorem section_preimage (tb : SectionTable V S b q H f X U)
    (tc : SectionTable V S c q H g X W)
    (mf : V.Map f V.omega b) (mg : V.Map g V.omega c)
    (pre : ∀ i, V.mem i V.omega → Pre V.toSets x r (V.app g i) (V.app f i))
    (mn : V.mem n V.omega) (mz : V.mem z S) :
    Pre V.toSets x r (V.app W (V.ordered n z)) (V.app U (V.ordered n z)) := by
  intro t
  rw [tb.2.2 _ mn _ mz,tc.2.2 _ mn _ mz,section_test_iff mf,section_test_iff mg]
  constructor
  · rintro ⟨i,mi,act,hit⟩
    obtain ⟨tx,m⟩ := (pre i mi t).mp hit
    exact ⟨tx,i,mi,act,m⟩
  rintro ⟨tx,i,mi,act,m⟩
  exact ⟨i,mi,act,(pre i mi t).mpr ⟨tx,m⟩⟩

theorem stronger_on_factor (sig : Sigma V.toSets y c) (mr : Meas V.toSets x b y c r)
    (law : PushLaw V x b μ c r ν) (ma : V.mem a c) (md : V.mem d c)
    (pp : Pre V.toSets x r a p) (pe : Pre V.toSets x r d e)
    (below : Stronger V.toSets μ p e) : Stronger V.toSets ν a d := by
  obtain ⟨u,hu⟩ := difference V.laws a d
  have mu := sig.2.2.1 _ _ _ ma md hu
  obtain ⟨v,mv,pv⟩ := mr.2 _ mu
  obtain ⟨w,hw,zero⟩ := below
  have eq : v = w := by
    apply V.laws.ext
    intro t
    rw [pv,hu,hw,pp,pe]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,fun m => h.2.2 m.2⟩,
      fun h => ⟨h.1.1,h.1.2,fun hit => h.2 ⟨h.1.1,hit⟩⟩⟩
  exact ⟨u,hu,(law _ _ mu mv pv).trans (by rwa [eq])⟩

/-- The refining condition and the entire tag table are read on a
single internal countable coordinate factor, with its true push law. -/
structure SectionFactor (V : ZFCModel.{0}) (j x b μ S q H f X U p s y c r ν g W a : V.obj)
    : Prop where
  sub : V.sub s j
  small : V.AtMost s V.omega
  alg : Algebra V s y c
  projection : Meas V.toSets x b y c r
  bits : Restricts V x s r
  prob : Probability V.toSets y c ν
  law : PushLaw V x b μ c r ν
  positive : Positive V.toSets c ν a
  condition : Pre V.toSets x r a p
  tags : V.Map g V.omega c
  tagRead : ∀ i, V.mem i V.omega → Pre V.toSets x r (V.app g i) (V.app f i)
  sections : SectionTable V S c q H g X W
  exactRead : ∀ n, V.mem n V.omega → ∀ z, V.mem z S →
    Pre V.toSets x r (V.app W (V.ordered n z)) (V.app U (V.ordered n z))

theorem positive_section_factor (alg : Algebra V j x b) (pr : Probability V.toSets x b μ)
    (mf : V.Map f V.omega b) (tb : SectionTable V S b q H f X U)
    (hp : Positive V.toSets b μ p) :
    ∃ s y c r ν g W a, SectionFactor V j x b μ S q H f X U p s y c r ν g W a := by
  obtain ⟨w,mw,first,rest⟩ := prepend_event mf hp.1
  obtain ⟨s,y,c,r,h,_,_,sj,sm,ay,mr,rr,mh,pre,_⟩ := sequence_readout alg mw
  obtain ⟨ν,prob,law⟩ := push_probability pr ay.2.1 mr
  obtain ⟨g,mg,funG⟩ := shifted_roster mh
  have tag (i) (mi : V.mem i V.omega) : Pre V.toSets x r (V.app g i) (V.app f i) := by
    rw [funG _ mi,← rest _ mi]
    exact pre _ (V.laws.infinity.1.2 _ mi)
  obtain ⟨Y,W,tc⟩ := section_table ay mg S q H
  have eq : Y = X := V.laws.ext _ _ fun t => (tc.1 t).trans (tb.1 t).symm
  subst Y
  have a := (mh.2 _ V.laws.infinity.1.1).1
  have pa := pre _ V.laws.infinity.1.1
  rw [first] at pa
  exact ⟨s,y,c,r,ν,g,W,_,sj,sm,ay,mr,rr,prob,law,
    ⟨a,fun h => hp.2 ((law _ _ a hp.1 pa).symm.trans h)⟩,pa,mg,tag,tc,
    fun _ mn _ mz => section_preimage tb tc mf mg tag mn mz⟩

end
end IU11122
