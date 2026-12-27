import IU11122FactorRule

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

/-- Test the error on its actual pullback. This avoids quantifying over
a probability oracle or applying a function on an unspecified argument. -/
def PullSmall (V : ZFCModel.{0}) (one' x b μ r t k : V.obj) :=
  ∃ e w u, V.mem e b ∧ Pull V x r t e ∧ V.atPair μ e w ∧
    u = V.ordered one' k ∧ ¬ V.mem u w

theorem dPullSmall (V : ZFCModel.{0}) (one' x b μ r t k : Nat) :
    V.D (fun z => PullSmall V (z one') (z x) (z b) (z μ) (z r) (z t) (z k)) := by
  unfold PullSmall
  repeat' first | apply dPull | apply D.orderedEq | apply D.atom | apply D.atPair |
    apply D.both | apply D.neg | apply D.some

theorem pull_small (pr : Probability V.toSets x b μ) (mr : Meas V.toSets x b y c r)
    (law : PushLaw V x b μ c r ν) (mt : V.mem t c) :
    PullSmall V V.one x b μ r t k ↔ Small V ν t k := by
  obtain ⟨_,mm⟩ := pr.2.1
  unfold Small
  constructor
  · rintro ⟨e,w,_,me,pu,m,rfl,no⟩
    rw [law t e mt me ((pull_iff mr.1).mp pu),map_at mm m]
    exact no
  obtain ⟨e,me,pu⟩ := mr.2 t mt
  rw [law t e mt me pu]
  exact fun no => ⟨e,_,_,me,(pull_iff mr.1).mpr pu,(mm.2 _ me).2,rfl,no⟩

def RowsRule (V : ZFCModel.{0}) (ω nul one' x b μ s y c r h q d f U H Z : V.obj) :=
  V.Map d ω ω ∧ V.atPair d nul one' ∧ V.Map f ω c ∧
  (∃ B, V.Map U ω B) ∧ (∃ B, V.Map H ω B) ∧ (∃ B, V.Map Z ω B) ∧
  ∃ B, ∀ n, V.mem n ω → ∃ m i k t u T L,
    V.atPair d n m ∧ i = V.succ n ∧ V.atPair d i k ∧ NatAdd V.toSets m m k ∧
    V.atPair f n t ∧ V.atPair U n u ∧ V.atPair H n T ∧ V.atPair Z n L ∧
    PullSmall V one' x b μ r t k ∧ Ready V s y c q h m t u ∧
    TableRow V y c q h m t u T ∧ PackedRow V u T m L B

theorem dRowsRule (V : ZFCModel.{0}) (ω nul one' x b μ s y c r h q d f U H Z : Nat) :
    V.D (fun z => RowsRule V (z ω) (z nul) (z one') (z x) (z b) (z μ) (z s)
      (z y) (z c) (z r) (z h) (z q) (z d) (z f) (z U) (z H) (z Z)) := by
  unfold RowsRule
  repeat' first | apply dPullSmall | apply dReady | apply dTableRow | apply dPackedRow |
    apply codeNatAdd | apply D.graph | apply D.atPair | apply D.atom | apply D.succEq |
    apply D.both | apply D.some | apply D.imp | apply D.every

theorem row_rule_intro (pr : Probability V.toSets x b μ)
    (mr : Meas V.toSets x b y c r) (law : PushLaw V x b μ c r ν)
    (tab : Tables V s y c ν q h d f U H) (pack : Packed V d U H Z) :
    RowsRule V V.omega V.empty V.one x b μ s y c r h q d f U H Z := by
  obtain ⟨B,rows⟩ := pack.rows
  obtain ⟨_,mH⟩ := tab.graphs
  obtain ⟨_,mZ⟩ := pack.graphs
  have dy := tab.dy
  have first := (dy.map.2 _ V.laws.infinity.1.1).2
  rw [dy.first] at first
  refine ⟨dy.map,first,tab.errors,⟨_,tab.supports⟩,tab.graphs,pack.graphs,B,?_⟩
  intro n hn
  have err := tab.errors.2 _ hn
  refine ⟨_,_,_,_,_,_,_,(dy.map.2 _ hn).2,rfl,(dy.map.2 _ (V.laws.infinity.1.2 n hn)).2,
    dy.dbl n hn,err.2,(tab.supports.2 _ hn).2,(mH.2 _ hn).2,(mZ.2 _ hn).2,
    (pull_small pr mr law err.1).mpr (tab.bound n hn),⟨tab.finite _ hn,?_⟩,
    tab.row _ hn,rows _ hn⟩
  intro i hi
  obtain ⟨w,edge,cell⟩ := (tab.row n hn).2 i hi
  exact ⟨w,(pair_domain (tab.row _ hn).1 edge).2,cell⟩

theorem row_rule_elim (pr : Probability V.toSets x b μ)
    (mr : Meas V.toSets x b y c r) (law : PushLaw V x b μ c r ν)
    (rule : RowsRule V V.omega V.empty V.one x b μ s y c r h q d f U H Z) :
    Tables V s y c ν q h d f U H ∧ Packed V d U H Z := by
  obtain ⟨md,first,mf,⟨_,mu⟩,⟨_,mh⟩,⟨_,mz⟩,B,rows⟩ := rule
  have each (n) (hn : V.mem n V.omega) :
      NatAdd V.toSets (V.app d n) (V.app d n) (V.app d (V.succ n)) ∧
      Small V ν (V.app f n) (V.app d (V.succ n)) ∧
      FiniteSubset V.toSets (V.app U n) s ∧
      TableRow V y c q h (V.app d n) (V.app f n) (V.app U n) (V.app H n) ∧
      PackedRow V (V.app U n) (V.app H n) (V.app d n) (V.app Z n) B := by
    obtain ⟨m,_,k,t,u,T,L,dm,rfl,dk,add,ft,uu,ht,zl,sm,ok,tr,pa⟩ := rows n hn
    rw [map_at md dm,map_at md dk,map_at mf ft,map_at mu uu,map_at mh ht,map_at mz zl]
    exact ⟨add,(pull_small pr mr law (pair_domain mf ft).2).mp sm,ok.1,tr,pa⟩
  have fin (n) (hn : V.mem n V.omega) := (each n hn).2.2.1
  have pack (n) (hn : V.mem n V.omega) := (each n hn).2.2.2.2
  have su : V.Map U V.omega (V.power s) :=
    ⟨mu.1,fun n hn => ⟨(V.laws.power_spec _ _).mpr (fin n hn).1,(mu.2 _ hn).2⟩⟩
  refine ⟨⟨⟨md,map_at md first,fun _ hn => (each _ hn).1⟩,mf,fun _ hn => (each _ hn).2.1,
    su,⟨_,mh⟩,fin,fun _ hn => (each _ hn).2.2.2.1⟩,⟨_,mz⟩,⟨B,pack⟩,?_⟩
  intro n hn
  have row := pack n hn
  refine ⟨finite_graph (finite_num V (md.2 n hn).1) row.1,?_⟩
  intro i hi
  obtain ⟨_,l,_,zl,table⟩ := row.2 _ hi
  rw [map_at row.1 zl]
  have fu := (fin _ hn).2
  exact ⟨table_small fu table,fun z hz =>
    let ma := ((table z).mp hz).1
    ⟨ma,finite_graph fu ma⟩⟩

end
end IU11122
