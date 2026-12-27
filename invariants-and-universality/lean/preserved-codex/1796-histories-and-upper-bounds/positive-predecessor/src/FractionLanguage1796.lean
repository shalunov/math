import InternalLaw1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

def Below (M : ZFCModel.{0}) (u v : M.obj) : Prop :=
  ∃ a b c d P Q, u = M.ordered a b ∧ v = M.ordered c d ∧
    M.Product a d P ∧ M.Product c b Q ∧ M.AtMost P Q

def AddTest (M : ZFCModel.{0}) (O I u v w : M.obj) : Prop :=
  ∃ a b c d e f X Y N D, u = M.ordered a b ∧ v = M.ordered c d ∧ w = M.ordered e f ∧
    M.Product a d X ∧ M.Product c b Y ∧
    (∀ z, M.mem z N ↔ (∃ x, M.mem x X ∧ z = M.ordered O x) ∨
      (∃ y, M.mem y Y ∧ z = M.ordered I y)) ∧ M.Product b d D ∧
    M.Equinum N e ∧ M.Equinum D f

theorem below_iff {q r : Radius M} : Below M (frac q) (frac r) ↔ q.le r := by
  constructor
  · rintro ⟨a,b,c,d,P,Q,u,v,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj u
    obtain ⟨rfl,rfl⟩ := ordered_inj v
    exact ⟨P,Q,h⟩
  · rintro ⟨P,Q,h⟩
    exact ⟨_,_,_,_,P,Q,rfl,rfl,h⟩

theorem addTest_iff {q r s : Radius M} :
    AddTest M M.empty M.one (frac q) (frac r) (frac s) ↔ q.sum r s := by
  constructor
  · rintro ⟨a,b,c,d,e,f,X,Y,N,D,u,v,w,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj u
    obtain ⟨rfl,rfl⟩ := ordered_inj v
    obtain ⟨rfl,rfl⟩ := ordered_inj w
    exact ⟨X,Y,N,D,h⟩
  · rintro ⟨X,Y,N,D,h⟩
    exact ⟨_,_,_,_,_,_,X,Y,N,D,rfl,rfl,rfl,h⟩

theorem dBelow (M : ZFCModel.{0}) (u v : Nat) :
    M.D (fun s => Below M (s u) (s v)) := by
  unfold Below
  repeat first | apply D.product | apply D.atMost | apply D.orderedEq | apply D.some | apply D.both

theorem dAddTest (M : ZFCModel.{0}) (O I u v w : Nat) :
    M.D (fun s => AddTest M (s O) (s I) (s u) (s v) (s w)) := by
  unfold AddTest
  repeat first | apply D.product | apply D.equi | apply D.orderedEq | apply D.some | apply D.both |
    apply D.every | apply D.iff | apply D.either | apply D.atom

def DistanceRules (M : ZFCModel.{0}) (O I two Q A m d : M.obj) : Prop :=
  (∀ x y, M.mem x A → M.mem y A → Test M d x y two) ∧
  (∀ x y u v, M.mem x A → M.mem y A → M.mem u Q → M.mem v Q → Below M u v →
    Test M d x y u → Test M d x y v) ∧
  (∀ x y u, M.mem x A → M.mem y A → M.mem u Q → Test M d x y u →
    ∃ v, M.mem v Q ∧ Below M v u ∧ ¬Below M u v ∧ Test M d x y v) ∧
  (∀ x u, M.mem x A → M.mem u Q → Test M d x x u) ∧
  (∀ x y, M.mem x A → M.mem y A → x ≠ y →
    ∃ u v, M.mem u Q ∧ M.mem v Q ∧ AddTest M O I u u v ∧ ¬Test M d x y v) ∧
  (∀ x y u, M.mem x A → M.mem y A → M.mem u Q → Test M d x y u → Test M d y x u) ∧
  (∀ x y z u v w, M.mem x A → M.mem y A → M.mem z A → M.mem u Q → M.mem v Q →
    M.mem w Q → AddTest M O I u v w → Test M d x y u → Test M d y z v → Test M d x z w) ∧
  ∀ a x y b c u, M.mem a A → M.mem x A → M.mem y A → Mult M m a x b →
    Mult M m a y c → M.mem u Q → (Test M d x y u ↔ Test M d b c u)

def BallRules (M : ZFCModel.{0}) (Q A d t : M.obj) : Prop :=
  (∀ x u, M.mem x A → M.mem u Q → ∃ V, M.mem V t ∧
    ∀ y, M.mem y V ↔ M.mem y A ∧ Test M d x y u) ∧
  ∀ x V, M.mem x A → M.mem V t → M.mem x V →
    ∃ u, M.mem u Q ∧ ∀ y, M.mem y A → Test M d x y u → M.mem y V

theorem dDistance (M : ZFCModel.{0}) (O I two Q A m d : Nat) :
    M.D (fun s => DistanceRules M (s O) (s I) (s two) (s Q) (s A) (s m) (s d)) := by
  unfold DistanceRules Test Mult
  repeat first | apply dBelow | apply dAddTest | apply D.atom | apply D.equal | apply D.atPair |
    apply D.orderedEq | apply D.both | apply D.iff | apply D.neg | apply D.imp | apply D.some |
    apply D.every

theorem dBallRules (M : ZFCModel.{0}) (Q A d t : Nat) :
    M.D (fun s => BallRules M (s Q) (s A) (s d) (s t)) := by
  unfold BallRules Test
  sets16410

end IU1796.Ground
