import MartinLR.Grid.Scores
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 160000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
open RR.Internal.Cubical
variable {X Y Z D : Real M} {e k d a u R : N M}

/-- Full-array tables evaluated at the mark. The conditional and true
    scores use the same clipped list. j denotes the exponent of an
    allowed dyadic integer. -/
structure Row (M : Model.{u}) where
  n : N M
  inspect : N M
  chosen : N M
  numerator : N M
  H : N M → N M → N M → Prop
  graph : ∀ {Γ : Type u} {A : Ctx M Γ} {I J W : Γ → N M}, Num A I → Num A J →
    Num A W → IU823FO.D A (fun z => H (I z) (J z) (W z))

namespace Row
variable (U : Row M)
def Union (s j w : N M) := j ≤ U.n ∧
  ∃ l, U.n ≤ l ∧ l ≤ s ∧ U.H j l w
def Ever (j w : N M) := j ≤ U.n ∧ ∃ l, U.n ≤ l ∧ U.H j l w
def cost (q : N M) := q * pow U.chosen + U.numerator
def Valid (D : Real M) (q : N M) :=
  U.n ≤ U.inspect ∧ U.chosen ≤ U.n ∧ U.H U.chosen U.inspect (Cyl D U.n) ∧
  (∀ j l w, U.H j l w → Level U.n w) ∧
  ∀ j, j ≤ U.n → q*count (U.Ever j) ≤ U.numerator*(pow j*pow j)

theorem unionD (s : N M) : SeqDef M (U.Union s) := by
  intro Γ A J W j w
  let l := Num.norm (V.last A)
  exact (j.le (Num.const _)).and (D.exN (((Num.const _).le l).and
    ((l.le (Num.const _)).and (U.graph j.up l w.up))))

theorem everD (j : N M) : LocalPred M (U.Ever j) := by
  intro Γ A W w
  let l := Num.norm (V.last A)
  exact ((Num.const j).le (Num.const _)).and
    (D.exN (((Num.const _).le l).and (U.graph (Num.const _) l w.up)))

theorem union_bound (v : U.Valid D q) (s j : N M) :
    q*count (U.Union s j) ≤ U.numerator*(pow j*pow j) := by
  by_cases h : j ≤ U.n
  · have u : Card (U.Union s j) (count (U.Union s j)) :=
      finite_level (n:=U.n) (SeqDef.row (U.unionD s) j)
        (fun w ⟨_,l,_,_,y⟩ => v.2.2.2.1 j l w y)
    have b : Card (U.Ever j) (count (U.Ever j)) :=
      finite_level (n:=U.n) (U.everD j) (fun w ⟨_,l,_,y⟩ => v.2.2.2.1 j l w y)
    exact ll (mul_lle q (u.subset b (fun _ ⟨e,l,t,_,y⟩ => ⟨e,l,t,y⟩))) (v.2.2.2.2 j h)
  have z : count (U.Union s j) = 0 := (Card.zero (P:=U.Union s j) (fun _ w => h w.1)).value
  rw [z,←mul_eq,times_zero]
  exact zle _

def Kept (s a : N M) (list : Fn M) (w : N M) :=
  Clip list (count (Rows (U.Union s) (S a))) (2*pow a*pow a*pow a) w

theorem timely_word (v : U.Valid D q) (b : 0 < q)
    (c : First X e d u k) (t : ¬ Cross X e d u U.inspect)
    (small : U.cost q ≤ q*pow a)
    (l : Lists (Rows (U.Union k) (S a)) (count (Rows (U.Union k) (S a))) f) :
    U.Kept k a f (Cyl D U.n) := by
  apply true_word (n:=U.n) (U.unionD k) _ b small _ _ l
  · exact fun i w ⟨_,j,_,_,h⟩ => v.2.2.2.1 i j w h
  · exact fun i _ => U.union_bound v k i
  exact ⟨v.2.1,U.inspect,v.1,le_of_lt ((before_first c).mp t),v.2.2.1⟩
end Row

/-- Concrete completed-table data for a single tree. Last is the index
    of its unique terminal (empty) leaf. Length units use a common finite
    refinement. The root interval has length root and depth p. -/
structure Tree (M : Model.{u}) where
  p : N M
  r : N M
  root : N M
  q : N M
  last : N M
  len : Fn M
  word : Fn M
  depth : Fn M
  right : Fn M
  stopAt : Fn M
  row : N M → Row M
  listing : N M → Fn M

namespace Tree
variable (T : Tree M)
def timely (X : Real M) (e i : N M) :=
  ¬Cross X e (T.depth i) (T.right i) (T.row i).inspect

def kept (D : Real M) (i : N M) :=
  (T.row i).Kept (T.stopAt i) (limitExp T.p T.r) (T.listing i) (Cyl D (T.row i).n)

def cost (i : N M) := (T.row i).cost T.q

structure Data (X Z D : Real M) (e k : N M) : Prop where
  exponent : RootExponent k T.r
  den : 0 < T.q
  nonempty : 0 < T.root
  lenIn : Inside T.len
  costIn : Inside T.cost
  timelyD : LocalPred M (T.timely X e)
  keptD : LocalPred M (T.kept D)
  terminal : InCyl Z (T.word T.last)
  lastUpper : rank Z (T.depth T.last) < T.right T.last
  completed : ∀ i, i < T.last →
    First X e (T.depth i) (T.right i) (T.stopAt i)
  table : ∀ i, i < T.last → (T.row i).Valid D T.q
  lists : ∀ i, i < T.last →
    let B := Rows ((T.row i).Union (T.stopAt i)) (S (limitExp T.p T.r))
    Lists B (count B) (T.listing i)

def CostBound (C k : N M) :=
  sigma T.last (fun i => T.len i * T.cost i) ≤ C * (k*S k) * (pow T.p*T.root) * T.q

def TimingTrace (X : Real M) (e k : N M) (em : Fn M) :=
  ∀ j, j ≤ T.last → T.timely X e j →
    pow T.r * mass j T.len (T.timely X e) < 4*T.root →
    ∃ i, em (cp k i) = cp 1 (T.word j)

def Fails (D : Real M) := T.root < pow T.r * mass T.last T.len (T.kept D)

theorem fails {C : N M} (data : T.Data X Z D e k)
    (cut : ∀ d a, (∃ s, First X e d a s) ↔ a ≤ rank Z d)
    (h : T.CostBound C k) (b : C+2 ≤ k)
    (tr : T.TimingTrace X e k f) (ev : ∀ i, ¬Printed f k i Z) :
    T.Fails D := by
  have t : T.timely X e T.last :=
    fun z => nlt ((cut _ _).mp (first_exists ⟨_,z⟩)) data.lastUpper
  have y := completed_timely ev
    (show timelyPrinted f k T.len T.r T.root T.last (T.timely X e) T.word from ⟨t,tr⟩) data.terminal
  exact root_failure data.lenIn data.costIn data.timelyD data.keptD data.den data.nonempty
    data.exponent (weight_eventual b h) y (fun i hi z s =>
      (T.row i).timely_word (data.table i hi) data.den (data.completed i hi) z s (data.lists i hi))
end Tree
end Schedule

end MartinLR.Grid
