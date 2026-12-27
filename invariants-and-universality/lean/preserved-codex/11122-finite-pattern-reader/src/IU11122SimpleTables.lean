import IU11122FiniteLevels
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

variable {m T H U : V.obj}

def Ready (V : ZFCModel.{0}) (s y c q h m t u : V.obj) :=
  FiniteSubset V.toSets u s ∧ ∀ i, V.mem i m → ∃ e, V.mem e c ∧ TestCell V y q h m i u t e

theorem dReady (V : ZFCModel.{0}) (s y c q h m t u : Nat) :
    V.D (fun z => Ready V (z s) (z y) (z c) (z q) (z h) (z m) (z t) (z u)) := by
  unfold Ready
  repeat' first | apply dFin | apply dTestCell | apply D.atom | apply D.both |
    apply D.imp | apply D.every | apply D.some

theorem choose_errors (alg : Algebra V s y c) (pr : Probability V.toSets y c ν)
    (cl : FieldOf V s y l) (codes : RatioCodes V o q) (mh : V.Map h V.omega c)
    (dy : Dyadic V d) :
    ∃ f, V.Map f V.omega c ∧ Budgeted V ν d f ∧
      ∀ n, V.mem n V.omega → ∃ u, Ready V s y c q h (V.app d n) (V.app f n) u := by
  obtain ⟨_,mg⟩ := pr.2.1
  obtain ⟨R,hR⟩ := V.relate V.omega c (push s (push y (push c (push q (push h
    (push d (push ν (V.env V.one))))))))
    (fun z => ∃ m v k a p u, V.atPair (z 7) (z 0) m ∧ v = V.succ (z 0) ∧
      V.atPair (z 7) v k ∧ V.atPair (z 8) (z 1) a ∧ p = V.ordered (z 9) k ∧
      ¬ V.mem p a ∧ Ready V (z 2) (z 3) (z 4) (z 5) (z 6) m (z 1) u)
    (by repeat' first | apply dReady | apply D.atom | apply D.atPair | apply D.succEq |
          apply D.orderedEq | apply D.both | apply D.neg | apply D.some)
  obtain ⟨f,mf,sel⟩ := select hR (by
    intro n hn
    have sn := V.laws.infinity.1.2 n hn
    obtain ⟨t,u,mt,bnd,fin,ok⟩ := level_tests alg pr cl codes mh (dy.map.2 n hn).1
      (N.pos.mp (dy.pos ⟨n,hn⟩)) _ (dy.pos ⟨_,sn⟩)
    exact ⟨t,mt,_,_,_,_,_,u,(dy.map.2 n hn).2,rfl,(dy.map.2 _ sn).2,(mg.2 _ mt).2,
      rfl,bnd,fin,ok⟩)
  have atn (n) (hn : V.mem n V.omega) :
      Small V ν (V.app f n) (V.app d (V.succ n)) ∧
      ∃ u, Ready V s y c q h (V.app d n) (V.app f n) u := by
    obtain ⟨m,v,k,a,p,u,dm,sv,dk,va,eq,no,ok⟩ := sel n hn
    have e1 : V.app d n = m := map_at dy.map dm
    change v = V.succ n at sv
    have e2 : V.app d v = k := map_at dy.map dk
    have e3 : V.app ν (V.app f n) = a := map_at mg va
    change p = V.ordered V.one k at eq
    subst p k v a m
    exact ⟨no,u,ok⟩
  exact ⟨f,mf,fun _ hn => (atn _ hn).1,fun _ hn => (atn _ hn).2⟩

def TableRow (V : ZFCModel.{0}) (y c q h m t u T : V.obj) :=
  V.Map T m c ∧ ∀ i, V.mem i m → ∃ e, V.atPair T i e ∧ TestCell V y q h m i u t e

theorem dTableRow (V : ZFCModel.{0}) (y c q h m t u T : Nat) :
    V.D (fun z => TableRow V (z y) (z c) (z q) (z h) (z m) (z t) (z u) (z T)) := by
  unfold TableRow
  repeat' first | apply dTestCell | apply D.atom | apply D.graph | apply D.atPair |
    apply D.both | apply D.imp | apply D.every | apply D.some

theorem table_row (ok : Ready V s y c q h m t u) :
    ∃ T, TableRow V y c q h m t u T := by
  obtain ⟨R,hR⟩ := V.relate m c (push y (push q (push h (push m (push u (V.env t))))))
    (fun z => TestCell V (z 2) (z 3) (z 4) (z 5) (z 0) (z 6) (z 7) (z 1))
    (dTestCell V 5 6 7 8 0 9 10 1)
  obtain ⟨T,mt,sel⟩ := select hR ok.2
  exact ⟨T,mt,fun i hi => ⟨_,(mt.2 _ hi).2,sel i hi⟩⟩

/-- Three ground maps, chosen before any generic. At level n, one map
records an error event, another a finite subset of s, and the third the
finite graph of the threshold events controlled there. -/
structure Tables (V : ZFCModel.{0}) (s y c ν q h d f U H : V.obj) : Prop where
  dy : Dyadic V d
  errors : V.Map f V.omega c
  bound : Budgeted V ν d f
  supports : V.Map U V.omega (V.power s)
  graphs : ∃ w, V.Map H V.omega w
  finite : ∀ n, V.mem n V.omega → FiniteSubset V.toSets (V.app U n) s
  row : ∀ n, V.mem n V.omega →
    TableRow V y c q h (V.app d n) (V.app f n) (V.app U n) (V.app H n)

theorem make_tables (alg : Algebra V s y c) (pr : Probability V.toSets y c ν)
    (codes : RatioCodes V o q) (mh : V.Map h V.omega c) :
    ∃ d f U H, Tables V s y c ν q h d f U H := by
  obtain ⟨d,dy⟩ := make_dyadic V
  obtain ⟨l,fl⟩ := V.cut (V.power y) (push s (V.env y))
    (fun z => Local V (z 1) (z 2) (z 0)) (dLocal V 1 2 0)
  have cl : FieldOf V s y l := fun e => (fl e).trans
    (and_iff_right_of_imp fun h => (V.laws.power_spec _ _).mpr h.1)
  obtain ⟨f,mf,bg,ready⟩ := choose_errors alg pr cl codes mh dy
  obtain ⟨R,hR⟩ := V.relate V.omega (V.power s) (push s (push y (push c (push q
    (push h (push d (V.env f)))))))
    (fun z => ∃ m t, V.atPair (z 7) (z 0) m ∧ V.atPair (z 8) (z 0) t ∧
      Ready V (z 2) (z 3) (z 4) (z 5) (z 6) m t (z 1))
    (by repeat' first | apply dReady | apply D.atPair | apply D.both | apply D.some)
  obtain ⟨U,mU,atU⟩ := select hR (by
    intro n hn
    obtain ⟨u,hu⟩ := ready _ hn
    exact ⟨u,(V.laws.power_spec _ _).mpr hu.1.1,_,_,(dy.map.2 n hn).2,(mf.2 n hn).2,hu⟩)
  have ok (n) (hn : V.mem n V.omega) :
      Ready V s y c q h (V.app d n) (V.app f n) (V.app U n) := by
    obtain ⟨m,t,dm,ft,ok⟩ := atU _ hn
    have e1 : V.app d n = m := map_at dy.map dm
    have e2 : V.app f n = t := map_at mf ft
    rw [e1,e2]
    exact ok
  obtain ⟨P,hP⟩ := V.cartesian V.omega c
  obtain ⟨S,hS⟩ := V.relate V.omega (V.power P)
    (push y (push c (push q (push h (push d (push f (V.env U)))))))
    (fun z => ∃ m t u, V.atPair (z 6) (z 0) m ∧ V.atPair (z 7) (z 0) t ∧
      V.atPair (z 8) (z 0) u ∧ TableRow V (z 2) (z 3) (z 4) (z 5) m t u (z 1))
    (by repeat' first | apply dTableRow | apply D.atPair | apply D.both | apply D.some)
  obtain ⟨H,mH,sel⟩ := select hS (by
    intro n hn
    obtain ⟨T,ht⟩ := table_row (ok _ hn)
    refine ⟨T,(V.laws.power_spec _ _).mpr ?_,_,_,_,(dy.map.2 n hn).2,(mf.2 n hn).2,
      (mU.2 n hn).2,ht⟩
    intro a ha
    obtain ⟨i,hi,e⟩ := ht.1.1 a ha
    exact (hP _).mpr ⟨i,_,V.omega_ord.1 _ (dy.map.2 _ hn).1 _ hi,(ht.1.2 _ hi).1,e⟩)
  refine ⟨d,f,U,H,dy,mf,bg,mU,⟨_,mH⟩,fun _ hn => (ok _ hn).1,?_⟩
  intro n hn
  obtain ⟨m,t,u,dm,ft,uu,row⟩ := sel _ hn
  have e1 : V.app d n = m := map_at dy.map dm
  have e2 : V.app f n = t := map_at mf ft
  have e3 : V.app U n = u := map_at mU uu
  rw [e1,e2,e3]
  exact row

end
end IU11122
