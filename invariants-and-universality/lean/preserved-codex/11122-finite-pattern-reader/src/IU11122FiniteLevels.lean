import IU11122FiniteDensity
import IU11122Eventually
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

variable {m T S : V.obj}

/-- Entry zero is the virtual lower endpoint. Positive entries carry
an actual index into the original bank and agree off the common error. -/
def TestCell (V : ZFCModel.{0}) (y q h m i u t e : V.obj) :=
  Controls V y e u ∧
  ((i = V.empty ∧ e = y) ∨ (i ≠ V.empty ∧ ∃ n a w, V.mem n V.omega ∧
    w = V.ordered i m ∧ V.atPair q n w ∧ V.atPair h n a ∧ CloseOff V a e t))

theorem dTestCell (V : ZFCModel.{0}) (y q h m i u t e : Nat) :
    V.D (fun z => TestCell V (z y) (z q) (z h) (z m) (z i) (z u) (z t) (z e)) := by
  unfold TestCell CloseOff
  apply D.both (dControls V y e u)
  treeCode V <;> exact 0

theorem dFin (V : ZFCModel.{0}) (u s : Nat) :
    V.D (fun z => FiniteSubset V.toSets (z u) (z s)) := by
  unfold FiniteSubset
  treeCode V

theorem TestCell.relax (h0 : TestCell V y q h m i u t e) (uv : V.sub u v)
    (tw : V.sub t w) : TestCell V y q h m i v w e := by
  refine ⟨mono_controls h0.1 uv,?_⟩
  rcases h0.2 with l|⟨p,n,a,z,hn,ez,qn,hh,off⟩
  · exact .inl l
  exact .inr ⟨p,n,a,z,hn,ez,qn,hh,fun r no => off _ fun mt => no (tw _ mt)⟩

def AllTests (V : ZFCModel.{0}) (s y c ν q h m S : V.obj) :=
  ∀ M : N V, 0 < M → ∃ t u, V.mem t c ∧ Small V ν t M.val ∧
    FiniteSubset V.toSets u s ∧ ∀ i, V.mem i S →
      ∃ e, V.mem e c ∧ TestCell V y q h m i u t e

theorem test_class (s q h m : V.obj) (pr : Probability V.toSets y c ν) :
    ∃ H, ∀ S, V.mem S H ↔ V.sub S m ∧ AllTests V s y c ν q h m S := by
  obtain ⟨_,mv⟩ := pr.2.1
  obtain ⟨H,hH⟩ := V.cut (V.power m)
    (push s (push y (push c (push ν (push q (push h (push m (push V.omega
      (push V.empty (V.env V.one))))))))))
    (fun z => ∀ a, V.mem a (z 8) → a ≠ z 9 →
      ∃ t u w p, V.mem t (z 3) ∧ V.atPair (z 4) t w ∧ p = V.ordered (z 10) a ∧
        ¬ V.mem p w ∧ FiniteSubset V.toSets u (z 1) ∧ ∀ i, V.mem i (z 0) →
          ∃ e, V.mem e (z 3) ∧ TestCell V (z 2) (z 5) (z 6) (z 7) i u t e)
    (by
      repeat' first | apply dTestCell | apply dFin | apply D.atom | apply D.equal |
        apply D.atPair | apply D.orderedEq | apply D.both | apply D.neg |
        apply D.imp | apply D.some | apply D.every)
  refine ⟨H,fun S => (hH S).trans (and_congr (V.laws.power_spec _ _) ?_)⟩
  constructor
  · intro sel M hp
    obtain ⟨t,u,w,p,mt,tw,pe,no,fin,ok⟩ := sel M.val M.num (N.pos.mp hp)
    change p = V.ordered V.one M.val at pe
    have eq : V.app ν t = w := map_at mv tw
    subst p w
    exact ⟨t,u,mt,no,fin,ok⟩
  · intro sel a ma ne
    obtain ⟨t,u,mt,no,fin,ok⟩ := sel ⟨a,ma⟩ (N.pos.mpr ne)
    exact ⟨t,u,_,_,mt,(mv.2 _ mt).2,rfl,no,fin,ok⟩

theorem single_test (alg : Algebra V s y c) (pr : Probability V.toSets y c ν)
    (cl : FieldOf V s y l) (codes : RatioCodes V o q) (mh : V.Map h V.omega c)
    (mm : V.mem m V.omega) (mp : m ≠ V.empty)
    (mi : V.mem i m) (hp : 0 < M) :
    ∃ t u e, V.mem t c ∧ Small V ν t M.val ∧ FiniteSubset V.toSets u s ∧
      V.mem e c ∧ TestCell V y q h m i u t e := by
  by_cases hi : i = V.empty
  · refine ⟨V.empty,V.empty,y,local_event alg (local_empty V s y),?_,
      finite_zero _ _,pr.1.2.1,controls_space _ _ _,.inl ⟨hi,rfl⟩⟩
    unfold Small
    rw [pr.2.2.2.1]
    exact V.laws.empty_spec _
  have pos : PosRat V.toSets (V.ordered i m) :=
    ⟨i,m,⟨V.omega_ord.1 _ mm _ mi,mm,mp,rfl⟩,hi⟩
  obtain ⟨n,hn,eq⟩ := codes.2.2 _ ((codes.1 _).mpr pos)
  obtain ⟨e,t,he,mt,st,off⟩ := finite_density alg pr cl (mh.2 n hn).1 M hp
  obtain ⟨_,u,fin,co⟩ := (cl _).mp he
  exact ⟨t,u,e,mt,st,fin,(field_gen alg cl).2.1 _ he,co,
    .inr ⟨hi,n,_,_,hn,rfl,eq ▸ (codes.2.1.2 n hn).2,(mh.2 n hn).2,off⟩⟩

theorem level_tests (alg : Algebra V s y c) (pr : Probability V.toSets y c ν)
    (cl : FieldOf V s y l) (codes : RatioCodes V o q) (mh : V.Map h V.omega c)
    (mm : V.mem m V.omega) (mp : m ≠ V.empty) : AllTests V s y c ν q h m m := by
  obtain ⟨H,hH⟩ := test_class s q h m pr
  apply ((hH m).mp _).2
  refine finite_induction (V := V) (j := m) H ?_ ?_ ⟨fun _ h => h,finite_num V mm⟩
  · apply (hH _).mpr
    refine ⟨fun _ h => (V.laws.empty_spec _ h).elim,fun M _ =>
      ⟨V.empty,V.empty,local_event alg (local_empty V s y),?_,finite_zero _ _,
        fun _ h => (V.laws.empty_spec _ h).elim⟩⟩
    unfold Small
    rw [pr.2.2.2.1]
    exact V.laws.empty_spec _
  intro S i fin mi _ ih
  refine (hH _).mpr ⟨fun z hz =>
    ((V.adjoin_iff _ _ _).mp hz).elim (fin.1 z) (fun e => e.symm ▸ mi),?_⟩
  intro M hp
  obtain ⟨t,u,mt,st,fu,old⟩ := ((hH _).mp ih).2 _ (double_pos hp)
  obtain ⟨w,v,a,mw,sw,fv,ma,ca⟩ := single_test alg pr cl codes mh mm mp mi (double_pos hp)
  obtain ⟨z,mz,un⟩ := event_cup alg mt mw
  obtain ⟨k,fk,uk,vk⟩ := finite_join fu fv
  refine ⟨z,k,mz,small_cup pr mt mw un hp st sw,fk,?_⟩
  intro r hr
  rcases (V.adjoin_iff _ _ _).mp hr with rs|rfl
  · obtain ⟨e,me,ce⟩ := old _ rs
    exact ⟨e,me,ce.relax uk fun j hj => (un j).mpr (.inl hj)⟩
  exact ⟨a,ma,ca.relax vk fun j hj => (un j).mpr (.inr hj)⟩

end
end IU11122
