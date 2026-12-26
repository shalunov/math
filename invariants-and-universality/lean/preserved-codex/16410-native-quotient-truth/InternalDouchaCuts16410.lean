import InternalDouchaRelabel16410

/-! First-order definability of the literal rational-test algebra used
by the model-coded GCH host. The code retains actual model naturals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace IU16410.DouchaRoster

open ZFCModel
variable {M : ZFCModel.{0}}

def IsRadius (M : ZFCModel.{0}) (o z n d : M.obj) : Prop :=
  M.mem n o ∧ M.mem d o ∧ n ≠ z ∧ d ≠ z

theorem dIsRadius (M : ZFCModel.{0}) (o z n d : Nat) :
    M.D (fun s => IsRadius M (s o) (s z) (s n) (s d)) := by
  unfold IsRadius
  sets16410

def Compare (M : ZFCModel.{0}) (a b c d : M.obj) : Prop :=
  ∃ P Q, M.Product a d P ∧ M.Product c b Q ∧ M.AtMost P Q

theorem dCompare (M : ZFCModel.{0}) (a b c d : Nat) :
    M.D (fun s => Compare M (s a) (s b) (s c) (s d)) := by
  unfold Compare
  exact D.some (D.some ((D.product M (a+2) (d+2) 1).both
    ((D.product M (c+2) (b+2) 0).both (D.atMost M 1 0))))

def Tag (M : ZFCModel.{0}) (z o A B C : M.obj) : Prop :=
  ∀ x, M.mem x C ↔ (∃ y, M.mem y A ∧ x = M.ordered z y) ∨
    (∃ y, M.mem y B ∧ x = M.ordered o y)

theorem dTag (M : ZFCModel.{0}) (z o A B C : Nat) :
    M.D (fun s => Tag M (s z) (s o) (s A) (s B) (s C)) := by
  unfold Tag
  sets16410

def Add (M : ZFCModel.{0}) (z o a b c d e f : M.obj) : Prop :=
  ∃ P Q R S, M.Product a d P ∧ M.Product c b Q ∧ Tag M z o P Q R ∧
    M.Product b d S ∧ M.Equinum R e ∧ M.Equinum S f

theorem dAdd (M : ZFCModel.{0}) (z o a b c d e f : Nat) :
    M.D (fun s => Add M (s z) (s o) (s a) (s b) (s c) (s d) (s e) (s f)) := by
  unfold Add
  apply D.some
  apply D.some
  apply D.some
  apply D.some
  exact (D.product M (a+4) (d+4) 3).both ((D.product M (c+4) (b+4) 2).both
    ((dTag M (z+4) (o+4) 3 2 1).both ((D.product M (b+4) (d+4) 0).both
      ((D.equi M 1 (e+4)).both (D.equi M 0 (f+4))))))

def CutTest (M : ZFCModel.{0}) (d x y a b : M.obj) : Prop :=
  ∃ xy ab, xy = M.ordered x y ∧ ab = M.ordered a b ∧ M.atPair d xy ab

theorem dCutTest (M : ZFCModel.{0}) (d x y a b : Nat) :
    M.D (fun s => CutTest M (s d) (s x) (s y) (s a) (s b)) := by
  unfold CutTest
  sets16410

theorem cut_test_iff (q : Radius M) (d x y : M.obj) :
    CutTest M d x y q.num q.den ↔ q.small d x y :=
  ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem compare_iff (q r : Radius M) :
    Compare M q.num q.den r.num r.den ↔ q.le r := Iff.rfl

theorem add_iff (q r s : Radius M) :
    Add M M.empty M.one q.num q.den r.num r.den s.num s.den ↔ q.sum r s := Iff.rfl

def MulValues (M : ZFCModel.{0}) (m a b c : M.obj) : Prop :=
  ∃ p, p = M.ordered a b ∧ M.atPair m p c

theorem dMulValues (M : ZFCModel.{0}) (m a b c : Nat) :
    M.D (fun s => MulValues M (s m) (s a) (s b) (s c)) := by
  unfold MulValues
  sets16410

theorem mul_values_iff (G : GroupCode M) {x y z : M.obj}
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    MulValues M G.mul x y z ↔ G.prod x y = z := by
  obtain ⟨P,hP,m⟩ := G.binary
  exact ⟨fun ⟨_,rfl,h⟩ => map_at m h,fun e =>
    ⟨_,rfl,e ▸ (m.2 _ ((hP _).mpr ⟨x,y,hx,hy,rfl⟩)).2⟩⟩

end IU16410.DouchaRoster
#print axioms IU16410.DouchaRoster.dAdd
#print axioms IU16410.DouchaRoster.dCutTest
#print axioms IU16410.DouchaRoster.mul_values_iff
