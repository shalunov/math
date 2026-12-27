import IU11122NormalizedReader
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

variable {m T H U W Z X Y : V.obj}

theorem finite_graph (ma : FiniteSet V a) (mf : V.Map f a b) : FiniteSet V f := by
  obtain ⟨R,hR⟩ := V.relate f a (V.env V.empty)
    (fun z => ∃ v, z 0 = V.ordered (z 1) v) (by int16410)
  obtain ⟨r,mr,sel⟩ := select hR (by
    intro i hi
    obtain ⟨u,mu,eq⟩ := mf.1 i hi
    exact ⟨u,mu,_,eq⟩)
  refine finite_of_bound (V := V) ⟨r,mr,?_⟩ ma
  intro i j hi hj eq
  obtain ⟨u,hu⟩ := sel i hi
  obtain ⟨v,hv⟩ := sel j hj
  change i = V.ordered (V.app r i) u at hu
  change j = V.ordered (V.app r j) v at hv
  have ui := map_at mf (show V.atPair f (V.app r i) u from (show V.mem (V.ordered (V.app r i) u) f by rw [← hu]; exact hi))
  have vj := map_at mf (show V.atPair f (V.app r j) v from (show V.mem (V.ordered (V.app r j) v) f by rw [← hv]; exact hj))
  rw [eq] at ui
  rw [eq,← ui,vj] at hu
  exact hu.trans hv.symm

def PackedRow (V : ZFCModel.{0}) (u T m Z X : V.obj) :=
  V.Map Z m X ∧ ∀ i, V.mem i m → ∃ e L, V.atPair T i e ∧ V.atPair Z i L ∧ Table V u e L

theorem dTable (V : ZFCModel.{0}) (u e L : Nat) :
    V.D (fun z => Table V (z u) (z e) (z L)) := by
  unfold Table
  apply D.every
  apply D.iff (D.atom V 0 (L+1))
  apply D.both (liftgraph (tIndex V 0) (tIndex V (u+1)) (tTwo V))
  int16410

theorem dPackedRow (V : ZFCModel.{0}) (u T m Z X : Nat) :
    V.D (fun z => PackedRow V (z u) (z T) (z m) (z Z) (z X)) := by
  unfold PackedRow
  repeat' first | apply dTable | apply D.graph | apply D.atom | apply D.atPair |
    apply D.both | apply D.some | apply D.imp | apply D.every

theorem pack_row (us : V.sub u s) (pr : V.Product s V.two X) (mt : V.Map T m c) :
    ∃ Z, PackedRow V u T m Z (V.power (V.power X)) := by
  obtain ⟨R,hR⟩ := V.relate m (V.power (V.power X)) (push T (V.env u))
    (fun z => ∃ e, V.atPair (z 2) (z 0) e ∧ Table V (z 3) e (z 1))
    (by repeat' first | apply dTable | apply D.atPair | apply D.both | apply D.some)
  obtain ⟨Z,mz,sel⟩ := select hR (by
    intro i hi
    obtain ⟨L,hL⟩ := tabulate V u (V.app T i)
    refine ⟨L,(V.laws.power_spec _ _).mpr ?_,_,(mt.2 _ hi).2,hL⟩
    intro a ha
    have ma := ((hL _).mp ha).1
    apply (V.laws.power_spec _ _).mpr
    intro q hq
    obtain ⟨k,hk,eq⟩ := ma.1 _ hq
    exact (pr _).mpr ⟨k,_,us _ hk,(ma.2 _ hk).1,eq⟩)
  refine ⟨Z,mz,?_⟩
  intro i hi
  obtain ⟨e,te,read⟩ := sel _ hi
  exact ⟨e,_,te,(mz.2 _ hi).2,read⟩

/-- A sequence of finite graphs. Each entry in a graph is itself a
finite set of assignments on that level's chosen support. -/
structure Packed (V : ZFCModel.{0}) (d U H Z : V.obj) : Prop where
  graphs : ∃ B, V.Map Z V.omega B
  rows : ∃ X, ∀ n, V.mem n V.omega →
    PackedRow V (V.app U n) (V.app H n) (V.app d n) (V.app Z n) X
  finite : ∀ n, V.mem n V.omega → FiniteSet V (V.app Z n) ∧
    ∀ i, V.mem i (V.app d n) → FiniteSet V (V.app (V.app Z n) i) ∧
      ∀ a, V.mem a (V.app (V.app Z n) i) → V.Map a (V.app U n) V.two ∧ FiniteSet V a

theorem pack_tables (tab : Tables V s y c ν q h d f U H) : ∃ Z, Packed V d U H Z := by
  obtain ⟨X,hX⟩ := V.cartesian s V.two
  let B := V.power (V.power X)
  obtain ⟨Y,hY⟩ := V.cartesian V.omega B
  obtain ⟨_,mH⟩ := tab.graphs
  obtain ⟨R,hR⟩ := V.relate V.omega (V.power Y) (push d (push U (push H (V.env B))))
    (fun z => ∃ m u T, V.atPair (z 2) (z 0) m ∧ V.atPair (z 3) (z 0) u ∧
      V.atPair (z 4) (z 0) T ∧ PackedRow V u T m (z 1) (z 5))
    (by repeat' first | apply dPackedRow | apply D.atPair | apply D.both | apply D.some)
  obtain ⟨Z,mz,sel⟩ := select hR (by
    intro n hn
    obtain ⟨L,hL⟩ := pack_row (tab.finite _ hn).1 hX (tab.row _ hn).1
    refine ⟨L,(V.laws.power_spec _ _).mpr ?_,_,_,_,(tab.dy.map.2 _ hn).2,
      (tab.supports.2 _ hn).2,(mH.2 _ hn).2,hL⟩
    intro z hz
    obtain ⟨i,hi,eq⟩ := hL.1.1 _ hz
    exact (hY _).mpr ⟨i,_,V.omega_ord.1 _ (tab.dy.map.2 _ hn).1 _ hi,(hL.1.2 _ hi).1,eq⟩)
  have row (n) (hn : V.mem n V.omega) :
      PackedRow V (V.app U n) (V.app H n) (V.app d n) (V.app Z n) B := by
    obtain ⟨m,u,T,dm,uu,ht,ok⟩ := sel _ hn
    have e1 : V.app d n = m := map_at tab.dy.map dm
    have e2 : V.app U n = u := map_at tab.supports uu
    have e3 : V.app H n = T := map_at mH ht
    rw [e1,e2,e3]
    exact ok
  refine ⟨Z,⟨_,mz⟩,⟨B,row⟩,?_⟩
  intro n hn
  have r := row _ hn
  refine ⟨finite_graph (finite_num V (tab.dy.map.2 _ hn).1) r.1,?_⟩
  intro i hi
  obtain ⟨e,L,_,zl,table⟩ := r.2 _ hi
  rw [map_at r.1 zl]
  have fin := (tab.finite _ hn).2
  exact ⟨table_small fin table,fun a ha =>
    let m := ((table a).mp ha).1
    ⟨m,finite_graph fin m⟩⟩

end
end IU11122
