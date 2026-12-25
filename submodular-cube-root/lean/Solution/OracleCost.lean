import Solution.OracleBits

/-! ## The rational separation pass, measured from the coefficient tables

The machine has indexed rational vectors and incidence bit vectors. It can
scan a finite row table in either order, with each row visited once.
Arithmetic, rational comparison, Boolean operations, register selection,
table reads and writes, and list pushes each count as one instruction.
A vector scan is charged at its full length. List nodes may store handles
to bit vectors, and the output is copied in the final masking pass.
Loop progression is implicit. The bit tariff for one instruction at peak
width w is Coin.tariff w. The source of the coefficient tables, including
the LP, is separate from this pass. -/

open Finset
namespace Cube.Fit.OracleCost
open OracleBits

/-- Two zero accumulators. Each row in below uses five loads, a product,
comparison, conjunction, selection and addition. Each row in fromScale
uses four loads, equality, selection, product and addition. The final
flag and probability use four loads, two products, comparison, division,
minimum, selection and one write. -/
def flag (m : ℕ) := 2 + m * (10 + 8) + 11

/-- Per threshold, four list and table operations, then for each position
two reads, comparison, conjunction and a write. -/
def threshold (n : ℕ) := 4 + n * 5

/-- One candidate handle, two zero accumulators, a Boolean reset and
two reads, two selections and two additions per row, with full scans of
the two incidence vectors (two reads, conjunction and disjunction).
Finish with subtraction, a comparison to zero, and a branch. -/
def check (n m : ℕ) := 3 + m * (7 + n * 4) + 3

/-- For each output position accumulate the union of the sample rows,
then read the selected set and mask the result. -/
def mask (n m : ℕ) := 1 + n * (4 + 2*m)

/-- Scale read and result push, plus flag and threshold preparation.
There are a listed vertices and c listed rows, allowing repetitions. -/
def setup (n m a c : ℕ) := 2 + n * flag m + c * (a+1) * threshold n

def tests (n m : ℕ) := m * (m * (n+1) + 1)

def arithmeticBound (n m : ℕ) :=
  m * (setup n m n m + Coin.arithmeticBound n m n) + tests n m * check n m + mask n m

/-- Controls fit in separate indices for rows, positions and list offsets.
The comparison scratch space also covers cross-products. -/
def operand (b m : ℕ) :=
  2 + b + coinWidth b + leftWidth b m + rightWidth b m + scoreWidth b m

def frame (b n m a c : ℕ) :=
  2 * operand b m + 1 + n + m + a + c + c*(c*(a+1)+1)

def widthBound (b n m : ℕ) :=
  frame b n m n m + Coin.widthBound (coinWidth b) n m

def bitBound (b n m : ℕ) := arithmeticBound n m * Coin.tariff (widthBound b n m)

variable {V I : Type} [DecidableEq V] [Fintype I] [Fintype V]
  {v t p q : I → ℚ} {k : ℚ} {δ : ℚ → V → ℚ} {y : I → V → ℚ}
  {n m b : ℕ}

/-- Realized comparisons stop at the first strictly positive score. -/
def scan (A : I → Finset V) (p q : I → ℚ) : List (Finset V) → Finset V × ℕ
  | [] => (∅,0)
  | E::l =>
      if 0 < worth A p q E then (E,1) else
        let next := scan A p q l
        (next.1, next.2+1)

omit [Fintype V] in
lemma scan_spec (A : I → Finset V) (p q : I → ℚ) (l : List (Finset V)) :
    (scan A p q l).1 = selectCut A p q l ∧ (scan A p q l).2 ≤ l.length := by
  induction l with
  | nil => simp [scan,selectCut]
  | cons E l ih =>
    rw [scan,selectCut,List.length_cons]
    by_cases h : 0 < worth A p q E
    · simp [h]
    · simp only [ite_eq_right h]
      exact ⟨ih.1,Nat.succ_le_succ ih.2⟩

def oneRun (b : ℕ) (vs : List V) (A : I → Finset V)
    (v t p q : I → ℚ) (k : ℚ) (δ : ℚ → V → ℚ) (y : I → V → ℚ) (j : I) :=
  Coin.measured (coinWidth b) A p q (coins A v t p q k (t j) (δ (t j)) y) vs

def generated (vs : List V) (js : List I) (A : I → Finset V)
    (t : I → ℚ) (δ : ℚ → V → ℚ) (run : I → Coin.Output V) :=
  js.flatMap fun j => (run j).answer :: thresholdList vs js A (δ (t j))

def runOps (run : I → Coin.Output V) (js : List I) := (js.map fun j => (run j).ops).sum
def runPeak (run : I → Coin.Output V) (js : List I) :=
  js.foldr (fun j w => max (run j).peak w) 0

def measured (b : ℕ) (vs : List V) (js : List I) (A : I → Finset V)
    (v t p q : I → ℚ) (k : ℚ) (δ : ℚ → V → ℚ) (y : I → V → ℚ) : Coin.Output V :=
  let run := oneRun b vs A v t p q k δ y
  let l := generated vs js A t δ run
  let z := scan A p q l
  let n := Fintype.card V
  let m := Fintype.card I
  ⟨z.1 ∩ univ.biUnion A,
    js.length * setup n m vs.length js.length + runOps run js + z.2 * check n m + mask n m,
    frame b n m vs.length js.length + runPeak run js⟩

omit [Fintype V] [Fintype I] [DecidableEq V] in
lemma run_sums (run : I → Coin.Output V) (l : List I) {u w : ℕ}
    (hs : ∀ j, (run j).ops ≤ u ∧ (run j).peak ≤ w) :
    runOps run l ≤ l.length * u ∧ runPeak run l ≤ w := by
  induction l with
  | nil => simp [runOps,runPeak]
  | cons j l ih =>
    simp only [runOps,runPeak,List.map_cons,List.sum_cons,List.foldr_cons,List.length_cons,
      Nat.add_mul,Nat.one_mul] at ih ⊢
    rw [Nat.add_comm (run j).ops]
    exact ⟨Nat.add_le_add ih.1 (hs j).1,max_le (hs j).2 ih.2⟩

lemma trace_spec (vs : List V) (js : List I) (A : I → Finset V)
    (v : I → ℚ) (ht : ∀ j, Coin.Small b (t j))
    (hp : ∀ j, Coin.Small b (p j)) (hq : ∀ j, Coin.Small b (q j))
    (k : ℚ) (hδ : ∀ j i, Coin.Small b (δ (t j) i)) (y : I → V → ℚ) :
    let run := oneRun b vs A v t p q k δ y
    generated vs js A t δ run = candidates vs js A v t p q k δ y ∧
    runOps run js ≤ js.length * Coin.arithmeticBound (Fintype.card V) (Fintype.card I) vs.length ∧
    runPeak run js ≤ Coin.widthBound (coinWidth b) (Fintype.card V) (Fintype.card I) := by
  have H (j : I) := coin_round_cost A v t hp hq k (ht j) (hδ j) y vs
  dsimp only [oneRun] at H ⊢
  refine ⟨?_,run_sums _ _ (fun j => ⟨(H j).2.2.1,(H j).2.2.2.1⟩)⟩
  unfold generated candidates
  rw [List.flatMap_map]
  exact congrArg (fun f : I → List (Finset V) => js.flatMap f)
    (funext fun j => congrArg (fun x => x :: thresholdList vs js A (δ (t j))) (H j).1)

/-- Every partial rational accumulator for the front end. Quantifying
over arbitrary row subsets covers all prefixes of any table order. -/
structure Sized (b : ℕ) (A : I → Finset V) (v t p q : I → ℚ) (k : ℚ)
    (δ : ℚ → V → ℚ) (y : I → V → ℚ) : Prop where
  labels : ∀ j, Coin.Small b (v j)
  scales : ∀ j, Coin.Small b (t j)
  lhs : ∀ j, Coin.Small b (p j)
  rhs : ∀ j, Coin.Small b (q j)
  factor : Coin.Small b k
  gains : ∀ j i, Coin.Small b (δ (t j) i)
  base : ∀ j i, Coin.Small b (y j i)
  cheap : ∀ l, Coin.Small (operand b (Fintype.card I)) (k * v l)
  prod : ∀ j l i, Coin.Small (operand b (Fintype.card I))
    ((if t l = t j then p l else 0) * y l i)
  smallRows : ∀ j i (J : Finset I), Coin.Small (operand b (Fintype.card I))
    (∑ l ∈ J, if i ∈ A l ∧ k * v l ≤ t j then q l else 0)
  flow : ∀ j i (J : Finset I), Coin.Small (operand b (Fintype.card I))
    (∑ l ∈ J, (if t l = t j then p l else 0) * y l i)
  timesFour : ∀ j i, Coin.Small (operand b (Fintype.card I)) (4 * δ (t j) i)
  left : ∀ j i, Coin.Small (operand b (Fintype.card I))
    (4 * δ (t j) i * below A v q k (t j) i)
  quotient : ∀ j i, Coin.Small (operand b (Fintype.card I)) (δ (t j) i / t j)
  probabilities : ∀ j i, Coin.Small (coinWidth b) (coins A v t p q k (t j) (δ (t j)) y i)
  hits : ∀ (E : Finset V) (J : Finset I),
    Coin.Small (operand b (Fintype.card I)) (∑ l ∈ J, if (A l ∩ E).Nonempty then p l else 0) ∧
    Coin.Small (operand b (Fintype.card I)) (∑ l ∈ J, if (A l ∩ E).Nonempty then q l else 0)
  scores : ∀ E, Coin.Small (operand b (Fintype.card I)) (worth A p q E)

omit [Fintype V] in
lemma sized (A : I → Finset V) (hv : ∀ j, Coin.Small b (v j))
    (ht : ∀ j, Coin.Small b (t j)) (hp : ∀ j, Coin.Small b (p j))
    (hq : ∀ j, Coin.Small b (q j)) (hk : Coin.Small b k)
    (hδ : ∀ j i, Coin.Small b (δ (t j) i)) (hy : ∀ j i, Coin.Small b (y j i)) :
    Sized b A v t p q k δ y := by
  have hcoin : coinWidth b ≤ operand b (Fintype.card I) := by unfold operand;omega
  have hsum {c : ℕ} (J : Finset I) (h : sumWidth c (Fintype.card I) ≤ operand b (Fintype.card I))
      {f : I → ℚ} (he : ∀ l, Coin.Small c (f l)) :
      Coin.Small (operand b (Fintype.card I)) (∑ l ∈ J, f l) :=
    (Coin.Small.sum J he).mono ((Nat.mul_le_mul_right _ (card_le_univ J)).trans h)
  have hlow : sumWidth b (Fintype.card I) ≤ operand b (Fintype.card I) := by
    unfold operand scoreWidth
    omega
  refine ⟨hv, ht, hp, hq, hk, hδ, hy, fun l => (hk.mul (hv l)).mono hcoin,
    fun j l i => ((gate (hp l) _).mul (hy l i)).mono hcoin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i J
    exact hsum J hlow (fun l => gate (hq l) _)
  · intro j i J
    apply hsum (c:=coinWidth b) J
    · unfold operand rightWidth;omega
    · exact fun l => (gate (hp l) _).mul (hy l i)
  · intro j i
    exact (four.mul (hδ j i)).mono (by unfold operand leftWidth;omega)
  · intro j i
    exact (operands A v t hp hq k (t j) (hδ j) hy i).1.mono (by unfold operand;omega)
  · intro j i
    exact ((hδ j i).div (ht j)).mono hcoin
  · exact fun j => small_coins A v t p q k (ht j) (hδ j) y
  · intro E J
    exact ⟨hsum J hlow (fun l => gate (hp l) _), hsum J hlow (fun l => gate (hq l) _)⟩
  · exact fun E => (small_worth A hp hq E).mono (by unfold operand;omega)

/-- Comparison and arithmetic cross-products fit the reserved scratch width. -/
lemma scratch {x z : ℚ} {a c : ℕ}
    (hx : Coin.Small (operand b m) x) (hz : Coin.Small (operand b m) z) :
    (x.num * (z.den:ℤ)).natAbs ≤ 2^(frame b n m a c) ∧
    (z.num * (x.den:ℤ)).natAbs ≤ 2^(frame b n m a c) := by
  have h : operand b m + operand b m ≤ frame b n m a c := by unfold frame;omega
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) h
  exact ⟨(Coin.cross hx hz).trans e,(Coin.cross hz hx).trans e⟩

lemma front_mono {u w a c : ℕ} (hu : u ≤ n) (hw : w ≤ m) (ha : a ≤ n) (hc : c ≤ m) :
    frame b u w a c + Coin.widthBound (coinWidth b) u w ≤ widthBound b n m := by
  unfold widthBound frame operand leftWidth rightWidth scoreWidth sumWidth
    Coin.widthBound Coin.maxTest
  gcongr

lemma charge_mono {u w a c r z : ℕ} (hu : u ≤ n) (hw : w ≤ m) (ha : a ≤ n) (hc : c ≤ m)
    (hr : r ≤ c * (c*(a+1)+1)) (hz : z ≤ c * Coin.arithmeticBound u w a) :
    c * setup u w a c + z + r * check u w + mask u w ≤ arithmeticBound n m := by
  have hs : setup u w a c ≤ setup n m n m := by unfold setup flag threshold;gcongr
  have hk : check u w ≤ check n m := by unfold check;gcongr
  have ht : r ≤ tests n m := by apply hr.trans; unfold tests;gcongr
  have hm : mask u w ≤ mask n m := by unfold mask;gcongr
  have hq : Coin.arithmeticBound u w a ≤ Coin.arithmeticBound n m n := by
    unfold Coin.arithmeticBound Coin.maxTest;gcongr
  unfold arithmeticBound
  rw [Nat.mul_add m]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hc hs)
    (hz.trans (Nat.mul_le_mul hc hq))) (Nat.mul_le_mul ht hk)) hm

/-- A charged run of the separation pass. The eager candidate list is the
actual one, with repeated scales and thresholds. The score scan charges
only through the first successful candidate, or all candidates on a miss. -/
theorem separate_cost (vs : List V) (js : List I) (A : I → Finset V)
    (hn : Fintype.card V ≤ n) (hm : Fintype.card I ≤ m)
    (hvs : vs.length ≤ n) (hjs : js.length ≤ m)
    (hv : ∀ j, Coin.Small b (v j)) (ht : ∀ j, Coin.Small b (t j))
    (hp : ∀ j, Coin.Small b (p j)) (hq : ∀ j, Coin.Small b (q j)) (hk : Coin.Small b k)
    (hδ : ∀ j i, Coin.Small b (δ (t j) i)) (hy : ∀ j i, Coin.Small b (y j i)) :
    let z := measured b vs js A v t p q k δ y
    z.answer = separate vs js A v t p q k δ y ∧
    z.ops ≤ arithmeticBound n m ∧ z.peak ≤ widthBound b n m ∧
    z.ops * Coin.tariff z.peak ≤ bitBound b n m := by
  have ok := sized A hv ht hp hq hk hδ hy
  obtain ⟨actual,total,peak⟩ := trace_spec vs js A v ok.scales ok.lhs ok.rhs k ok.gains y
  obtain ⟨ans,visits⟩ := scan_spec A p q (candidates vs js A v t p q k δ y)
  rw [candidates_count] at visits
  have op := charge_mono hn hm hvs hjs visits total
  have w := (Nat.add_le_add_left peak (frame b (Fintype.card V) (Fintype.card I)
    vs.length js.length)).trans (front_mono hn hm hvs hjs)
  dsimp only [measured]
  rw [actual,ans]
  exact ⟨rfl,op,w,Nat.mul_le_mul op (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right w 2) 3))⟩

end Cube.Fit.OracleCost
