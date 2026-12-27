import IU11122ReadOffsets

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

/-- A product of Baire codes and arrays of input bits, indexed entirely
in the current model. -/
def Inputs (V : ZFCModel.{0}) (J X : V.obj) :=
  ∀ z, V.mem z X ↔ ∃ e b, z = V.ordered e b ∧ V.Map e V.omega V.omega ∧ V.Map b J V.two

theorem inputs_exist (V : ZFCModel.{0}) (J : V.obj) : ∃ X, Inputs V J X := by
  obtain ⟨B,hB⟩ := V.map_space V.omega V.omega
  obtain ⟨C,hC⟩ := V.map_space J V.two
  obtain ⟨X,hX⟩ := V.cartesian B C
  refine ⟨X,fun z => (hX z).trans ?_⟩
  exact ⟨fun ⟨e,b,me,mb,eq⟩ => ⟨e,b,eq,(hB _).mp me,(hC _).mp mb⟩,
    fun ⟨e,b,eq,me,mb⟩ => ⟨e,b,(hB _).mpr me,(hC _).mpr mb,eq⟩⟩

def StepTest (V : ZFCModel.{0}) (up : Bool) (L z q n : V.obj) :=
  ∃ e b v, z = V.ordered e b ∧ Lookup V L e b n v ∧
    (if up then RatLT V.toSets q v else RatLT V.toSets v q)

def TailTest (V : ZFCModel.{0}) (up : Bool) (L ω z q : V.obj) :=
  ∃ i, V.mem i ω ∧ ∀ n, V.mem n ω → ¬ V.mem n i → StepTest V up L z q n

def Lower (V : ZFCModel.{0}) (L ω Q z q : V.obj) :=
  V.mem q Q ∧ ∃ r, V.mem r Q ∧ RatLT V.toSets q r ∧ TailTest V true L ω z r

/-- The two interior tests and the rational gap criterion. Each pair of
distinct rational bounds must eventually be escaped on one side. -/
def Pass (V : ZFCModel.{0}) (L ω Q o z : V.obj) :=
  (∃ q, V.mem q Q ∧ Lower V L ω Q z q) ∧
  (∃ q, V.mem q Q ∧ V.mem q o ∧ TailTest V false L ω z q) ∧
  ∀ q, V.mem q Q → ∀ r, V.mem r Q → RatLT V.toSets q r →
    TailTest V true L ω z q ∨ TailTest V false L ω z r

def Tends (V : ZFCModel.{0}) (L z y : V.obj) :=
  (∀ q, V.mem q y → TailTest V true L V.omega z q) ∧
    ∀ r, PosRat V.toSets r → (∃ q, PosRat V.toSets q ∧ ¬ V.mem q y ∧ RatLT V.toSets q r) →
      TailTest V false L V.omega z r

theorem dStepTest (V : ZFCModel.{0}) (up : Bool) (L z q n : Nat) :
    V.D (fun s => StepTest V up (s L) (s z) (s q) (s n)) := by
  unfold StepTest
  cases up <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    repeat' first | apply dLookup | apply dLt | apply D.orderedEq | apply D.both | apply D.some

theorem dTailTest (V : ZFCModel.{0}) (up : Bool) (L ω z q : Nat) :
    V.D (fun s => TailTest V up (s L) (s ω) (s z) (s q)) := by
  unfold TailTest
  repeat' first | apply dStepTest | apply D.atom | apply D.both | apply D.some |
    apply D.neg | apply D.imp | apply D.every

theorem dLower (V : ZFCModel.{0}) (L ω Q z q : Nat) :
    V.D (fun s => Lower V (s L) (s ω) (s Q) (s z) (s q)) := by
  unfold Lower
  repeat' first | apply dTailTest | apply dLt | apply D.atom | apply D.both | apply D.some

theorem dPass (V : ZFCModel.{0}) (L ω Q o z : Nat) :
    V.D (fun s => Pass V (s L) (s ω) (s Q) (s o) (s z)) := by
  unfold Pass
  repeat' first | apply dLower | apply dTailTest | apply dLt | apply D.atom | apply D.both |
    apply D.either | apply D.imp | apply D.every | apply D.some

theorem test_for_value (lx : Lexicon V J A L) (me : V.Map e V.omega V.omega)
    (mn : V.mem n V.omega) (lk : Lookup V L e b n v) (up : Bool) :
    StepTest V up L (V.ordered e b) q n ↔
      (if up then RatLT V.toSets q v else RatLT V.toSets v q) := by
  constructor
  · rintro ⟨e',b',w,eq,hw,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact lookup_unique lx me mn hw lk ▸ h
  exact fun h => ⟨_,_,_,rfl,lk,h⟩

theorem tail_separation (lx : Lexicon V J A L) (inp : Inputs V J X) (mz : V.mem z X)
    (pq : PosRat V.toSets q) (pr : PosRat V.toSets r)
    (lo : TailTest V true L V.omega z q) (hi : TailTest V false L V.omega z r) :
    RatLT V.toSets q r := by
  obtain ⟨e,b,rfl,me,_⟩ := (inp _).mp mz
  obtain ⟨i,mi,h⟩ := lo
  obtain ⟨j,mj,g⟩ := hi
  let a : N V := ⟨i,mi⟩
  let c : N V := ⟨j,mj⟩
  let t := max a c
  have ei := h t.val t.num (fun h => (not_lt_of_ge (le_max_left a c)) (N.lt.mpr h))
  have ej := g t.val t.num (fun h => (not_lt_of_ge (le_max_right a c)) (N.lt.mpr h))
  obtain ⟨v,hv,_⟩ := lookup_total lx me b t.num
  have l : RatLT V.toSets q v := (test_for_value lx me t.num hv true).mp ei
  have u : RatLT V.toSets v r := (test_for_value lx me t.num hv false).mp ej
  exact rate_trans pq (lt_pos pq l) pr l u

end
end IU11122
