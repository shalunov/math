import LengthSymmetry1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- A single finite sum of nonnegative cuts. The entries and total
    are p-th powers. The index set Z can contain zero entries and the
    actual enumerated support is an internal finite set. -/
def FiniteMoment (M : ZFCModel.{0}) (Q R f Z X z : M.obj) :=
  M.Map X Z R ∧ M.mem z R ∧ Total M M.empty M.omega Z Q R f X z

def FailsMinkowski (M : ZFCModel.{0}) (Q R f B : M.obj) :=
  ∃ Z X Y W x y z, FiniteMoment M Q R f Z X x ∧ FiniteMoment M Q R f Z Y y ∧
    FiniteMoment M Q R f Z W z ∧
    (∀ i, M.mem i Z → M.sub (joinVal M f (M.app B (M.app X i)) (M.app B (M.app Y i)))
      (M.app B (M.app W i))) ∧
    ¬M.sub (joinVal M f (M.app B x) (M.app B y)) (M.app B z)

def FailsScaling (M : ZFCModel.{0}) (Q R f g B : M.obj) :=
  ∃ Z X Y x y u, FiniteMoment M Q R f Z X x ∧ FiniteMoment M Q R f Z Y y ∧ M.mem u R ∧
    (∀ i, M.mem i Z → M.app B (M.app Y i) = joinVal M g u (M.app B (M.app X i))) ∧
    M.app B y ≠ joinVal M g u (M.app B x)

def DoubleTest (M : ZFCModel.{0}) (f x y z w : M.obj) :=
  M.sub (joinVal M f x y) (joinVal M f (joinVal M f z w) (joinVal M f z w))

def FailsAddition (M : ZFCModel.{0}) (Q R f : M.obj) :=
  ∃ Z X Y W H x y z w, FiniteMoment M Q R f Z X x ∧ FiniteMoment M Q R f Z Y y ∧
    FiniteMoment M Q R f Z W z ∧ FiniteMoment M Q R f Z H w ∧
    (∀ i, M.mem i Z → DoubleTest M f (M.app X i) (M.app Y i) (M.app W i) (M.app H i)) ∧
    ¬DoubleTest M f x y z w

def ScalarCounterexample (M : ZFCModel.{0}) (Q R f g B : M.obj) :=
  FailsMinkowski M Q R f B ∨ FailsScaling M Q R f g B ∨ FailsAddition M Q R f

variable (D G : GroupCode M) {Q R S f g w P a Z τ θ L V B d σ e x : M.obj}

theorem MomentLength.finite (t : DirectStage D Q R S f g w P a Z τ θ L)
    (m : MomentLength D Q R f P Z L B V e) (hx : M.mem x D.carrier) :
    FiniteMoment M Q R f Z (M.app L x) (M.app V x) :=
  ⟨t.powers.map D hx,(m.total.1.2 _ hx).1,m.total.2 _ hx⟩

theorem MomentLength.entry (t : DirectStage D Q R S f g w P a Z τ θ L)
    (m : MomentLength D Q R f P Z L B V e) (hx : M.mem x D.carrier)
    (hi : M.mem (recordAt G σ d) Z) :
    M.app B (M.app (M.app L x) (recordAt G σ d)) = M.app d (M.app x (recordAt G σ d)) := by
  have k := ((t.roster.read G).mp hi).2.1
  have y := ((t.sum.sections _).mp hx).2.1 G _ hi
  rw [t.powers.read _ hx _ _ _ hi]
  exact (m.inverse.2.1 _ (k.norm.norm.2 _ y).1).2

end IU1796.History
