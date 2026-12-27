import IU11122GroundFamilyCondition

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

/-- For a query index i, the queried level is n and the ground point z
lies in the open interval named by its tag. -/
def ActiveTag (V : ZFCModel.{0}) (q H n z i : V.obj) :=
  ∃ m a h, QueryAt V q i n m a ∧ V.atPair H a h ∧ V.mem z h

theorem dActiveTag (V : ZFCModel.{0}) (q H n z i : Nat) :
    V.D (fun s => ActiveTag V (s q) (s H) (s n) (s z) (s i)) := by
  unfold ActiveTag QueryAt
  repeat' first | apply D.some | apply D.both | apply D.atom | apply liftatPair | apply tOrdered | apply tIndex

/-- Membership on the parameter side of a countable union of rectangles. -/
def SectionTest (V : ZFCModel.{0}) (q H f n z u : V.obj) :=
  ∃ i, V.mem i V.omega ∧ ActiveTag V q H n z i ∧ ∃ a, V.atPair f i a ∧ V.mem u a

theorem dSectionTest (V : ZFCModel.{0}) (q H f n z u : Nat) :
    V.D (fun s => SectionTest V (s q) (s H) (s f) (s n) (s z) (s u)) := by
  unfold SectionTest
  repeat' first | apply dActiveTag | apply D.some | apply D.both | apply D.atPair | apply D.atom | apply liftatom | apply tIndex | apply tOmega

theorem section_test_iff (mf : V.Map f V.omega b) :
    SectionTest V q H f n z u ↔
      ∃ i, V.mem i V.omega ∧ ActiveTag V q H n z i ∧ V.mem u (V.app f i) := by
  constructor
  · rintro ⟨i,mi,act,a,edge,hit⟩
    exact ⟨i,mi,act,(map_at mf edge).symm ▸ hit⟩
  exact fun ⟨i,mi,act,hit⟩ => ⟨i,mi,act,_,(mf.2 _ mi).2,hit⟩

theorem active_roster (alg : Algebra V j x b) (mf : V.Map f V.omega b) (q H n z : V.obj) :
    ∃ w, V.Map w V.omega b ∧ ∀ i, V.mem i V.omega →
      (ActiveTag V q H n z i → V.app w i = V.app f i) ∧
      (¬ ActiveTag V q H n z i → V.app w i = V.empty) := by
  obtain ⟨r,rel⟩ := V.relate V.omega b (push q (push H (push n (push z (push f (V.env V.empty))))))
    (fun s => (ActiveTag V (s 2) (s 3) (s 4) (s 5) (s 0) → V.atPair (s 6) (s 0) (s 1)) ∧
      (¬ ActiveTag V (s 2) (s 3) (s 4) (s 5) (s 0) → s 1 = s 7))
    (by repeat' first | apply dActiveTag | apply D.atPair | apply D.both | apply D.neg | apply D.imp | apply D.equal)
  obtain ⟨w,mw,rule⟩ := select rel (by
    intro i mi
    by_cases act : ActiveTag V q H n z i
    · exact ⟨_,(mf.2 _ mi).1,fun _ => (mf.2 _ mi).2,fun no => (no act).elim⟩
    exact ⟨_,event_empty alg,fun h => (act h).elim,fun _ => rfl⟩)
  exact ⟨w,mw,fun i mi => ⟨fun h => (map_at mf ((rule i mi).1 h)).symm,(rule i mi).2⟩⟩

theorem active_union (mf : V.Map f V.omega b) (_mw : V.Map w V.omega b)
    (rule : ∀ i, V.mem i V.omega →
      (ActiveTag V q H n z i → V.app w i = V.app f i) ∧
      (¬ ActiveTag V q H n z i → V.app w i = V.empty)) :
    UnionSeq V.toSets w e ↔ ∀ u, V.mem u e ↔ SectionTest V q H f n z u := by
  have step (u) : (∃ i, V.mem i V.omega ∧ V.mem u (V.app w i)) ↔
      SectionTest V q H f n z u := by
    rw [section_test_iff mf]
    constructor
    · rintro ⟨i,mi,hit⟩
      by_cases act : ActiveTag V q H n z i
      · rw [(rule i mi).1 act] at hit; exact ⟨i,mi,act,hit⟩
      rw [(rule i mi).2 act] at hit
      exact (V.laws.empty_spec _ hit).elim
    rintro ⟨i,mi,act,hit⟩
    exact ⟨i,mi,by rwa [(rule i mi).1 act]⟩
  exact ⟨fun un u => (un u).trans (step u),fun h u => (h u).trans (step u).symm⟩

/-- One internal graph on the full product of levels and real points. -/
def SectionTable (V : ZFCModel.{0}) (S b q H f X U : V.obj) :=
  V.Product V.omega S X ∧ V.Map U X b ∧ ∀ n, V.mem n V.omega →
    ∀ z, V.mem z S → ∀ u, V.mem u (V.app U (V.ordered n z)) ↔ SectionTest V q H f n z u

theorem section_table (alg : Algebra V j x b) (mf : V.Map f V.omega b) (S q H : V.obj) :
    ∃ X U, SectionTable V S b q H f X U := by
  obtain ⟨X,prod⟩ := V.cartesian V.omega S
  obtain ⟨r,rel⟩ := V.relate X b (push q (push H (V.env f)))
    (fun s => ∃ n z, s 0 = V.ordered n z ∧
      ∀ u, V.mem u (s 1) ↔ SectionTest V (s 2) (s 3) (s 4) n z u)
    (by repeat' first | apply dSectionTest | apply D.some | apply D.both | apply D.every | apply D.iff | apply D.atom | apply lifteq | apply tOrdered | apply tIndex)
  obtain ⟨U,mU,rule⟩ := select rel (by
    intro i mi
    obtain ⟨n,z,_,_,rfl⟩ := (prod i).mp mi
    obtain ⟨w,mw,read⟩ := active_roster alg mf q H n z
    obtain ⟨e,me,un⟩ := union_event alg.2.1 mw
    exact ⟨e,me,n,z,rfl,(active_union mf mw read).mp un⟩)
  refine ⟨X,U,prod,mU,?_⟩
  intro n mn z mz
  obtain ⟨n',z',eq,read⟩ := rule _ ((prod _).mpr ⟨_,_,mn,mz,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  exact read

end
end IU11122
